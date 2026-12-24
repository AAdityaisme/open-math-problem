#!/bin/bash
# lc.sh <root> <file.lean> <olean-out>
R=/Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; export PATH=$HOME/.elan/bin:$PATH
cd /Users/aadi/code/conjectures-lean && lake env bash -c "LEAN_PATH=$R/bridge/olean:$R/peer-files/lean/olean:$R/peer-files/lean2/olean:\$LEAN_PATH lean --root=$1 -o $3 $1/$2"
