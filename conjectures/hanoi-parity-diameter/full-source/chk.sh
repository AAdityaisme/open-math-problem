#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH; cd /Users/aadi/code/conjectures-lean
timeout 580 ../conjectures-scratch/slot.sh lean lake env lean Conj/HanoiParityDiameter.lean > ../conjectures-scratch/hanoi-parity-diameter/lean.log 2>&1; echo "exit $?" >> ../conjectures-scratch/hanoi-parity-diameter/lean.log
