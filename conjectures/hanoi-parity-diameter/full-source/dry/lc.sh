#!/bin/bash
R=/Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; export PATH=$HOME/.elan/bin:$PATH
cd /Users/aadi/code/conjectures-lean && for f in Chk Main2 Full; do lake env bash -c "LEAN_PATH=$R/dry/olean:$R/bridge/olean:$R/peer-files/lean/olean:$R/peer-files/lean2/olean:\$LEAN_PATH lean -M 9000 --root=$R/dry -o $R/dry/olean/Dry/$f.olean $R/dry/Dry/$f.lean" || exit 1; done
