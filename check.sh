#!/usr/bin/env bash
set -euo pipefail
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"

if ! command -v lake >/dev/null 2>&1; then
  echo "Error: lake not found. Install elan from https://lean-lang.org/install/." >&2
  exit 1
fi

lake build KdV KdVFull
python3 verification/verify.py "$@"
