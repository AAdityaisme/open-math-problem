#!/bin/bash
# Full rebuild of lean2 in dependency order (needs ../lean/olean: run ../lean/build.sh first).
# The 19 kernel runs Mehiri2/Run/*.lean need about 25-28 GB of RAM each for the large levels (measured on I10-I13). Default J=1 (one at a time, roughly 1-1.5 h
# in total); J=4 takes about 45 min but needs about 110 GB. Set J only if you have the memory.
set -e
cd "$(dirname "$0")"
J=${J:-1}
for f in Comp CompStep Walk3 DataInt DataSym Sem4 EWLemmas LbSound Forms E3a E3b E3c E3 CompInv SymInst \
         IntInst SymOK Final PEBasic PEIndex PEFinish PEStep PELegs PEBranch StepSound; do
  echo "== $f"; ./lc.sh Mehiri2/$f.lean --olean
done
ls Mehiri2/Run/*.lean | xargs -P "$J" -I{} sh -c './lc.sh {} --olean || { echo "FAIL {}"; exit 255; }'
echo "== Main2"; ./lc.sh Mehiri2/Main2.lean --olean
echo "== axioms"; ./lc.sh Axioms.lean
