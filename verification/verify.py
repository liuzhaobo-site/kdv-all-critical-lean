#!/usr/bin/env python3
"""Cross-platform verification suite for the KdV critical-length formalization."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Word-boundary scan across comment-stripped Lean code catches all modifier
# combinations (e.g. `public axiom`, `public opaque`, `public partial def`).
FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\b(?:sorryAx|sorry)\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[extern\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
]

CORE_DECLARATIONS = [
    "KdVFull.Paper.static_obstruction",
    "KdVFull.Paper.rotating_obstruction",
    "KdVFull.Paper.classification",
    "KdVFull.Paper.endpoint_powers",
    "KdVFull.Paper.dimension_formula",
    "KdVFull.Paper.dirichlet_balance",
    "KdVFull.Lift.classical_pair_exists",
    "KdVFull.Lift.classical_pair_unique",
    "KdVFull.Lift.backward_lift_from_data",
    "KdVFull.Lift.existsUnique_physical_profile",
    "KdVFull.Static.cubic_coefficient_zero",
    "KdVFull.Literature.explicit_cc04_profiles",
    "KdVFull.Literature.CC04.appendixZ_residual",
    "KdVFull.Literature.CC04.appendix_C3_fails_BVP",
    "KdVFull.Paper.large_time_sqrt_estimate",
    "KdVFull.Endpoints.sectorial_equals_balakrishnan",
    "KdVFull.Endpoints.real_sectorial_graph",
    "KdVFull.Arithmetic.first_mixed_length",
    "KdVFull.Arithmetic.dimension_iff_strict_length",
]

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:public|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+([\w.₀-₉'ₐ-ₜ]+)"
)


def run(cmd: list[str], env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        text=True,
        encoding="utf-8",
        errors="replace",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if proc.returncode != 0:
        raise SystemExit(f"Command failed ({proc.returncode}): {' '.join(cmd)}\n{proc.stdout}")
    return proc.stdout


def strip_comments(code: str) -> str:
    while "/-" in code:
        cleaned = re.sub(r"/-(?:(?!/-|-/)[\s\S])*?-/", " ", code)
        if cleaned == code:
            raise SystemExit("Unclosed block comment encountered during source scan.")
        code = cleaned
    return re.sub(r"--[^\n]*", "", code)


def extract_public_theorems(cleaned: str) -> list[str]:
    names: list[str] = []
    ns: list[str] = []
    for line in cleaned.splitlines():
        if m := re.fullmatch(r"\s*namespace\s+([\w.]+)\s*", line):
            ns.append(m[1])
        elif ns and line.strip() == f"end {ns[-1]}":
            ns.pop()
        elif re.match(r"^\s*(?:@\[[^\]]+\]\s*)*private\b", line):
            continue
        elif m := DECL_RE.match(line):
            names.append(".".join([*ns, m[1]]))
    return names


def scan_sources_and_collect_theorems() -> tuple[int, list[str], list[str], set[str], set[str]]:
    kdvfull_files = [ROOT / "KdVFull.lean"] + sorted((ROOT / "KdVFull").rglob("*.lean"))
    base_root = ROOT / "deps" / "kdv_base"
    kdvbase_files = [base_root / "KdV.lean"] + sorted((base_root / "KdV").rglob("*.lean"))
    contract_files = [ROOT / "verification" / "PaperContracts.lean"]

    all_files = kdvfull_files + kdvbase_files + contract_files
    hits: list[str] = []
    kdvfull_theorems: list[str] = []
    kdvbase_theorems: list[str] = []

    for path in all_files:
        cleaned = strip_comments(path.read_text(encoding="utf-8-sig"))
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(cleaned):
                hits.append(f"  {path.relative_to(ROOT).as_posix()}: matched {label}")
        if path in kdvfull_files:
            kdvfull_theorems.extend(extract_public_theorems(cleaned))
        elif path in kdvbase_files:
            kdvbase_theorems.extend(extract_public_theorems(cleaned))

    if hits:
        raise SystemExit("Forbidden Lean constructs found:\n" + "\n".join(hits))

    kdvfull_mods = {
        ".".join(p.relative_to(ROOT).with_suffix("").parts) for p in kdvfull_files
    }
    kdvbase_mods = {
        ".".join(p.relative_to(base_root).with_suffix("").parts) for p in kdvbase_files
    }
    return len(all_files), kdvfull_theorems, kdvbase_theorems, kdvfull_mods, kdvbase_mods


def check_toolchain(lean: str) -> str:
    expected = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    version_out = run([lean, "--version"]).strip()
    m = re.search(r"version\s+([0-9]+\.[0-9]+\.[0-9]+[^\s,)]*)", version_out)
    if not m or m.group(1) != expected:
        raise SystemExit(f"Lean version mismatch: expected {expected}, got: {version_out}")
    return m.group(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Run `lake build KdVFull` before checking.")
    parser.add_argument(
        "--full-replay",
        action="store_true",
        help="Replay all KdVFull and bundled KdV base modules with leanchecker.",
    )
    args = parser.parse_args()

    file_count, kdvfull_thms, kdvbase_thms, kdvfull_mods, kdvbase_mods = (
        scan_sources_and_collect_theorems()
    )
    print(f"[1/4] Source scan passed: {file_count} Lean files, 0 forbidden constructs.")

    if args.build:
        print("[build] Running `lake build KdV KdVFull`...")
        run(["lake", "build", "KdV", "KdVFull"])

    probe = (
        "import json, os, shutil; "
        "print(json.dumps([os.environ['LEAN_PATH'], shutil.which('lean'), shutil.which('leanchecker')]))"
    )
    lean_path, lean, checker = json.loads(
        run(["lake", "env", sys.executable, "-c", probe]).splitlines()[-1]
    )
    if not lean or not checker:
        raise SystemExit("Both `lean` and `leanchecker` must be available in the active toolchain.")

    ver = check_toolchain(lean)
    print(f"[2/4] Toolchain check passed: Lean {ver}.")

    contract_src = ROOT / "verification" / "PaperContracts.lean"
    with tempfile.TemporaryDirectory(prefix="kdv-verify-") as tmpdir:
        tmp = Path(tmpdir)
        out_olean = tmp / "verification" / "PaperContracts.olean"
        out_olean.parent.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + lean_path, LEAN_NUM_THREADS="1")

        run([lean, "-j1", "-DwarningAsError=true", "-o", str(out_olean), str(contract_src)], env=env)
        replay_out = run([checker, "-v", "verification.PaperContracts"], env=env)
        replayed = re.findall(r"^replaying ([\w.]+)\s*$", replay_out, re.M)
        if replayed != ["verification.PaperContracts"]:
            raise SystemExit(f"Unexpected leanchecker replay output: {replayed}")
        print("[3/4] External PaperContracts check and leanchecker replay passed (0 warnings).")

        # Deduplicate while preserving order; verify all core declarations are included.
        seen: set[str] = set()
        all_decls: list[str] = []
        for d in [
            *CORE_DECLARATIONS,
            "KdVFull.ManuscriptContracts.real_sectorial_domain",
            *kdvfull_thms,
            *kdvbase_thms,
        ]:
            if d not in seen:
                seen.add(d)
                all_decls.append(d)

        missing_core = [d for d in CORE_DECLARATIONS if d not in set(kdvfull_thms)]
        if missing_core:
            raise SystemExit(f"Core declarations not found in KdVFull sources: {missing_core}")

        audit_file = tmp / "AuditAxioms.lean"
        lines = [
            "module",
            "import KdV",
            "import KdVFull",
            "import verification.PaperContracts",
            *[f"#print axioms {d}" for d in all_decls],
        ]
        audit_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        axiom_out = run([lean, "-j1", str(audit_file)], env=env)

        found: dict[str, list[str]] = {}
        pat = re.compile(
            r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        )
        for name, raw_axioms in pat.findall(axiom_out):
            found[name] = [a.strip() for a in raw_axioms.split(",") if a.strip()]

        missing = [d for d in all_decls if d not in found]
        if missing:
            raise SystemExit(f"Missing axiom audit entries ({len(missing)}): {missing[:10]}")

        bad = {
            d: sorted(set(ax) - ALLOWED_AXIOMS)
            for d, ax in found.items()
            if set(ax) - ALLOWED_AXIOMS
        }
        if bad:
            raise SystemExit(f"Unexpected axioms detected: {bad}")
        print(
            f"[4/4] Axiom audit passed: {len(all_decls)} public theorems/lemmas "
            f"({len(kdvfull_thms)} in KdVFull, {len(kdvbase_thms)} in KdV base, plus external contract) "
            f"use only {sorted(ALLOWED_AXIOMS)}."
        )

    if args.full_replay:
        print("[full-replay] Running `lake env leanchecker -v KdVFull`...")
        replay_main = run(["lake", "env", "leanchecker", "-v", "KdVFull"])
        replayed_main = set(re.findall(r"^replaying ([\w.]+)\s*$", replay_main, re.M))
        if replayed_main != kdvfull_mods:
            raise SystemExit(
                f"KdVFull kernel replay mismatch: {sorted(replayed_main ^ kdvfull_mods)[:10]}"
            )
        print(f"[full-replay] KdVFull kernel replay passed ({len(replayed_main)} modules).")

        print("[full-replay] Running `lake env leanchecker -v KdV`...")
        replay_base = run(["lake", "env", "leanchecker", "-v", "KdV"])
        replayed_base = set(re.findall(r"^replaying ([\w.]+)\s*$", replay_base, re.M))
        if replayed_base != kdvbase_mods:
            raise SystemExit(
                f"KdV base kernel replay mismatch: {sorted(replayed_base ^ kdvbase_mods)[:10]}"
            )
        print(f"[full-replay] KdV base kernel replay passed ({len(replayed_base)} modules).")


if __name__ == "__main__":
    main()
