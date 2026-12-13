# Lean 4 Formalization: Obstructions to Local Null Controllability of the KdV Equation at All Critical Lengths

This repository contains a self-contained Lean 4 formalization accompanying the paper:

> **Yuesheng Zhuo and Zhaobo Liu**,
> *Obstructions to local null controllability of the KdV equation at all critical lengths*.

> **Download**: The complete self-contained source tree (404 Lean files, verification scripts, and checksums) is published as a release archive (`kdv-all-critical-lean-v1.0.1.zip` and `SHA256SUMS.txt`) under [Releases](https://github.com/liuzhaobo-site/kdv-all-critical-lean/releases/tag/v1.0.1).

Every theorem, corollary, proposition, and lemma in the paper—together with the cubic power-series comparison (Section 3.2), the Appendix C residual check (Remark 3.2), the large-time square-root controllability estimate at non-static critical lengths, and the sectorial fractional powers of the KdV differential operator—is proved without `sorry`, `admit`, custom axioms, or `native_decide`. All exported theorems depend exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Repository Layout

- `KdVFull.lean`, `KdVFull/`: main formalization library (226 Lean modules).
- `deps/kdv_base/`: bundled base library (`KdV`, 177 Lean modules) providing the linear KdV semigroup, weak energy solutions (`NguyenSolution`), and core estimates.
- `verification/PaperContracts.lean`: standalone contract file outside the proof library that imports only `KdVFull` and type-checks the exact statements of all seven numbered results (including the unrestricted existence/uniqueness and small-data estimates of Lemma 4.1, and the large-time square-root control estimate of Corollary 1.3(iii)), the real sectorial domain identification, the Section 3.2 cubic-coefficient and Wronskian checks, and the Remark 3.2 Appendix C residual/boundary checks.
- `verification/verify.py`: cross-platform verification script (source scan, strict contract compilation, axiom audit, and `leanchecker` replay).
- `check.sh`: convenience wrapper running `lake build KdV KdVFull` followed by `verification/verify.py`.

## Correspondence with Paper Results

| Paper Reference | Formalized Statement | Lean Declaration | Source File |
|---|---|---|---|
| **Theorem 1.1** | All-time bidirectional obstruction & exponential lower bound at $L = 2\pi n$ in $\mathcal{E}_T$ | `KdVFull.Paper.static_obstruction` | `KdVFull/Static/DirichletBalance.lean` |
| **Theorem 1.2** | Uniform small-time, small-$L^2(0,T)$ obstruction when $\dim_{\mathbb R}\mathcal{M}_L \ge 2$ | `KdVFull.Paper.rotating_obstruction` | `KdVFull/Endpoints/ObstructionTheorems.lean` |
| **Corollary 1.3** | Sharp classification across all $L > 0$ with explicit control-size quantifiers | `KdVFull.Paper.classification` | `KdVFull/Endpoints/Classification.lean` |
| **Corollary 1.3(iii)** | Large-time local exact controllability with $\|u\|_2 \le C\sqrt{\|y_0\|_2 + \|y_T\|_2}$ | `KdVFull.Paper.large_time_sqrt_estimate` | `KdVFull/Endpoints/Classification.lean` |
| **Corollary 1.4** | Minimal obstruction exponent $s = 0$ in $(D(A^s), H^s(0,T))$ for all $L \in \mathcal{N}$ | `KdVFull.Paper.endpoint_powers` | `KdVFull/Endpoints/EndpointPowers.lean` |
| **Corollary 1.4 (calculus)** | Equivalence of Dunford sectorial powers and closed Balakrishnan graph (including $\ker A \ne \{0\}$) | `KdVFull.Endpoints.sectorial_equals_balakrishnan` | `KdVFull/Endpoints/SectorialCalculus.lean` |
| **Proposition 2.1** | Dimension formula for $\mathcal{M}_L$ via positive representations and divisor sums | `KdVFull.Paper.dimension_formula` | `KdVFull/Spectrum/UnobservableDimension.lean` |
| **Lemma 3.1** | Forced Dirichlet eigenvalue balance law in $\mathcal{E}_T$ | `KdVFull.Paper.dirichlet_balance` | `KdVFull/Static/DirichletBalance.lean` |
| **Section 3.2** | Vanishing of the cubic cascade integral $\iint \alpha\beta\sin x\,dx\,dt = 0$ | `KdVFull.Static.cubic_coefficient_zero` | `KdVFull/Static/CubicCoefficient.lean` |
| **Section 3.2** | Exact Wronskian proof that $\delta_\lambda'(L) - \psi_\lambda'(L) = 0$ in Coron–Crépeau Lemma 11 | `KdVFull.Literature.explicit_cc04_profiles` | `KdVFull/Literature/ExplicitProfiles.lean` |
| **Remark 3.2** | Unconjugated $-e^{2ib_0x}$ ODE residual in (C.6) and right-endpoint failure of printed (C.3) | `KdVFull.Literature.CC04.appendixZ_residual`, `KdVFull.Literature.CC04.appendix_C3_fails_BVP` | `KdVFull/Literature/AppendixBoundaryProblem.lean` |
| **Lemma 4.1** | Unrestricted existence & uniqueness of the backward zero-energy Lax lift on $[0,T]\times\overline{I}$ | `KdVFull.Lift.existsUnique_physical_profile` | `KdVFull/Lift/PairUniqueness.lean` |
| **Lemma 4.1** | Small-data positivity $f > 1/2$ and $H^2(I)$ estimates on the physical cylinder | `KdVFull.Lift.backward_lift_from_data` | `KdVFull/Lift/DataLift.lean` |

### Note on Internal Proof Realizations

All exported theorem, corollary, proposition, and lemma statements—together with the Section 3.2 Wronskian proof and the Remark 3.2 Appendix C checks—match the manuscript verbatim and are checked directly in `verification/PaperContracts.lean`. Internally, `KdVFull` realizes three intermediate proofs via mathematically equivalent routes: Lemma 3.1 uses an $H^{-2}$ absolute-continuity / Lebesgue-point derivation (equivalent to the manuscript's Steklov forward time average); Lemma 4.1 derives its small-data bounds via a backward energy-ball Gronwall argument (equivalent to the manuscript's $\|f-1\|_2^2$ energy Gronwall estimate); and Theorem 1.2 uses a cubic-weight moment functional (equivalent to the manuscript's $\frac{\kappa}{L^2}\|xP\|_2^2$ moment functional). Because the formal contracts and kernel replay verify the exact exported statements, the formal guarantee for every stated result is unaffected.

## Building and Verification

### Prerequisites

- [elan](https://lean-lang.org/install/) (automatically installs the pinned toolchain `leanprover/lean4:v4.35.0` from `lean-toolchain`)
- Python 3.9+

### Quick Verification

Download the pinned Mathlib cache, build the full library, and run the verification suite:

```bash
lake exe cache get
./check.sh
```

On Windows (or to run the steps individually):

```bash
lake exe cache get
lake build KdV KdVFull
python3 verification/verify.py
```

To additionally run a full standalone kernel replay over all 226 `KdVFull` modules and all 177 bundled `KdV` base modules via `leanchecker` (several minutes on a single core):

```bash
python3 verification/verify.py --full-replay
```

By default, `./check.sh` builds `KdV` and `KdVFull`, scans all 404 Lean files for forbidden constructs, compiles `verification/PaperContracts.lean` with `-DwarningAsError=true`, replays `verification.PaperContracts` via `leanchecker`, and audits `#print axioms` across every public theorem and lemma in both `KdVFull` and `deps/kdv_base`.

## License

This repository is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
