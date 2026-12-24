#!/bin/bash
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
# usage: lc.sh Mehiri/Foo.lean [--olean]   -- checks a file; with --olean also writes olean/Mehiri/Foo.olean
L=$(cd "$(dirname "$0")/." && pwd)
F=$1
cd ${FC} || exit 1
if [ "$2" == "--olean" ]; then
  O=$L/olean/${F%.lean}.olean; mkdir -p $(dirname $O)
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:\$LEAN_PATH nice lean --root=$L -o $O $L/$F"
else
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:\$LEAN_PATH nice lean --root=$L $L/$F"
fi
