#!/bin/bash
# Rebuild every file in dependency order and print the axiom report.
set -e
cd "$(dirname "$0")"
mkdir -p olean/Mehiri
for f in Seqs ThmE AnchorArith Puzzle ThreePeg Defs Parity Upper Anchor AnchorStep Main ThmI; do
  echo "== $f"
  rm -f "olean/Mehiri/$f.olean"
  if ! out=$(./lc.sh "Mehiri/$f.lean" --olean 2>&1); then printf '%s\n' "$out"; echo "FAILED: $f"; exit 1; fi
  if printf '%s\n' "$out" | grep -E "error|sorry"; then echo "FAILED: $f"; exit 1; fi
done
echo "== Axioms"
./lc.sh Mehiri/Axioms.lean
echo "ALL FILES BUILT"
