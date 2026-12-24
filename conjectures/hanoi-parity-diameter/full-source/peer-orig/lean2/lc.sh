#!/bin/bash
: "${FC:?set FC to a Lean 4.33.1 + Mathlib project directory (one where lake env works)}"
# usage: lc.sh Mehiri2/Foo.lean [--olean]  -- checks a file; with --olean also writes olean/Mehiri2/Foo.olean
# Imports both the existing development (../lean/olean, read-only) and this directory's oleans.
# Extra lean flags via LCFLAGS (e.g. LCFLAGS="--tstack=4000000").
L=$(cd "$(dirname "$0")/." && pwd)
L1=$(cd "$(dirname "$0")/../lean" && pwd)
F=$1
cd ${FC} || exit 1
if [ "$2" == "--olean" ]; then
  O=$L/olean/${F%.lean}.olean; mkdir -p $(dirname $O)
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:$L1/olean:\$LEAN_PATH nice lean $LCFLAGS --root=$L -o $O.tmp $L/$F && mv $O.tmp $O"
else
  PATH=$HOME/.elan/bin:$PATH lake env bash -c "LEAN_PATH=$L/olean:$L1/olean:\$LEAN_PATH nice lean $LCFLAGS --root=$L $L/$F"
fi
