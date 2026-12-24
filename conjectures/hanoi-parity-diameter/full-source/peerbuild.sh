#!/bin/bash
# builds the light peer modules (no Run files) with our Mathlib; oleans stay in scratch
export FC=/Users/aadi/code/conjectures-lean PATH=$HOME/.elan/bin:$PATH
R=/Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; S=/Users/aadi/code/conjectures-scratch/slot.sh
run(){ # dir module
 cd $R/peer-files/$1; o=olean/$2.olean; [ -s $o ] && return 0
 s=$(date +%s); $S lean ./lc.sh $2.lean --olean > $R/blog/$(basename $2).log 2>&1; rc=$?
 echo "$2 rc=$rc $(( $(date +%s)-s ))s errors=$(grep -c 'error' $R/blog/$(basename $2).log)" >> $R/peerbuild.log
 [ -s $o ] || { echo "STOP $2" >> $R/peerbuild.log; exit 1; }; }
mkdir -p $R/blog
for f in Seqs ThmE AnchorArith Puzzle ThreePeg Defs Parity Upper Anchor AnchorStep Main ThmI; do run lean Mehiri/$f; done
for f in Comp CompStep Walk3 DataInt DataSym Sem4 EWLemmas LbSound Forms E3a E3b E3c E3 CompInv SymInst IntInst SymOK Final PEBasic PEIndex PEFinish PEStep PELegs PEBranch StepSound; do run lean2 Mehiri2/$f; done
echo DONE >> $R/peerbuild.log
