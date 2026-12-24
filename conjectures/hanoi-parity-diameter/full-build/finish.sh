#!/bin/bash
# resumes the certificate queue, then assembles Main2 and the unconditional theorem
cd /Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; sed -i '/^STOP/d' split.log
split/all.sh && split/build.sh peer1 Main2 && split/build.sh lc Full && grep axioms blog/Full.log
