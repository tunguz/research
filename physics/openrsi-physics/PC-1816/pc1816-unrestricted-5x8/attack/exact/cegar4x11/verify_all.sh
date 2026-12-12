#!/bin/zsh
# Track B2 replay: re-verify the exact 4x11 UNSAT of the main run end to end (about 2 minutes).
#  1. both certificate checkers on the 25 combinatorial certificates (B1's standalone checker with
#     core matching, and B2's independently written checker);
#  2. regenerate the exact-only CNF from the state file (re-checking every certificate first),
#     re-solve it with CaDiCaL (DRAT proof) and three other solvers;
#  3. audit the CNF (base + lex + exactly the union of the cores' relabelling orbits);
#  4. check the DRAT proof with the forward RUP checker drup_check (compiled from drup_check.c).
set -eu
HERE=${0:A:h}
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
cd $HERE
[[ -x ./drup_check ]] || cc -O2 -o drup_check drup_check.c -lz
echo "== 1a. B1 standalone checker";  $PY ../certify/check_certificates.py certificates --cores B2=state_fresh.json | tail -1
echo "== 1b. B2 independent checker"; $PY check_comb_independent.py state_fresh.json certificates | tail -1
echo "== 2. regenerate + re-solve";   $PY final_check.py state_fresh.json --proof --cross glucose4,maplechrono,minisat22 --out proof --name P4B11_B2 | tail -4
echo "== 3. CNF audit";               $PY cnf_audit.py state_fresh.json proof/P4B11_B2.cnf.gz
echo "== 4. DRAT check";              ./drup_check proof/P4B11_B2.cnf.gz proof/P4B11_B2.drat.gz | tail -2
