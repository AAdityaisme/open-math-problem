#!/bin/bash
# compile one lean2 module of the (patched) peer copy, with time and peak memory
R=/Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; export PATH=$HOME/.elan/bin:$PATH
cd /Users/aadi/code/conjectures-lean && lake env bash -c "LEAN_PATH=$R/split/olean:$R/peer-files/lean/olean:$R/peer-files/lean2/olean:\$LEAN_PATH; export LEAN_PATH; python3 -c 'import subprocess,resource,sys,time;t=time.time();r=subprocess.call(sys.argv[1:]);print(\"rc\",r,\"wall %.0fs\"%(time.time()-t),\"cpu %.0fs\"%resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime,\"peakMB\",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024);sys.exit(r)' lean -M 9000 --root=$R/peer-files/lean2 -o $R/peer-files/lean2/olean/Mehiri2/$1.olean $R/peer-files/lean2/Mehiri2/$1.lean"
