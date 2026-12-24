#!/bin/bash
# split/lc.sh <module name>: checks Split/<name>.lean, writes its olean, reports time and peak memory
R=/Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; export PATH=$HOME/.elan/bin:$PATH
cd /Users/aadi/code/conjectures-lean && lake env bash -c "LEAN_PATH=$R/split/olean:$R/bridge/olean:$R/peer-files/lean/olean:$R/peer-files/lean2/olean:\$LEAN_PATH; export LEAN_PATH; python3 -c 'import subprocess,resource,sys,time;t=time.time();r=subprocess.call(sys.argv[1:]);print(\"rc\",r,\"wall %.0fs\"%(time.time()-t),\"peakMB\",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024);sys.exit(r)' lean -M 9000 --root=$R/split -o $R/split/olean/Split/$1.olean $R/split/Split/$1.lean"
