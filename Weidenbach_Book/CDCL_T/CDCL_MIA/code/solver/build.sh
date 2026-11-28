#!/usr/bin/env bash
# Builds ./mia from code/solver, using the exported modules in
# ../full_procedure (MIA_Solver) and ../constraint_only (MIA_Solver_Alt).
set -euo pipefail
cd "$(dirname "$0")"
ghc -O2 -i../full_procedure:../constraint_only -outputdir build Main.hs -o mia "$@"
