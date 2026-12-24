#!/bin/bash
cd /Users/aadi/code/conjectures-scratch/hanoi-parity-diameter
split/build.sh peer1 RunI1 RunI2 RunI3 SymInst E3a E3b E3c E3 CompInv SymOK Final PEBasic PEIndex PEFinish PEStep PELegs PEBranch StepSound || exit 1
for r in I4 S0 S1 S2 S3 S4 S5 I5 I6 I7 I8 I9 I10 I11 I12 I13; do split/build.sh lc ${r}p0 ${r}p1 ${r}p2 $r || exit 1; done
echo ALLDONE >> split.log
