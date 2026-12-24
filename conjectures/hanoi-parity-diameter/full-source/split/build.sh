#!/bin/bash
# split/build.sh <peer1|lc> <modules...>: build in order through the shared slot, stop at first failure, log to split.log
cd /Users/aadi/code/conjectures-scratch/hanoi-parity-diameter; k=$1; shift
for f in "$@"; do
 o=peer-files/lean2/olean/Mehiri2/$f.olean; [ $k = lc ] && o=split/olean/Split/$f.olean
 [ -s $o ] && continue
 ../slot.sh lean split/$k.sh $f > blog/$f.log 2>&1; echo "$f $(grep '^rc' blog/$f.log) errors=$(grep -c error blog/$f.log)" >> split.log
 [ -s $o ] || { echo "STOP $f" >> split.log; exit 1; }
done; echo "END $*" >> split.log
