#!/bin/bash
# Rebuild a witness: peel prefix + kissat on the remaining core.
#   ./reproduce.sh 24   -> peel (K=6 half, K'=2 half), T=60  (kissat 4.0.4: 1238 s on a shared 8-core box)
#   ./reproduce.sh 26   -> peel (K=7 half, K'=2 half), T=65  (1185 s)
# Needs kissat on PATH (https://github.com/arminbiere/kissat).
set -e
cd "$(dirname "$0")"
n=${1:-24}
if [ "$n" = 24 ]; then K=6; T=60; else K=7; T=65; fi
P=$(python3 peel2.py $n | awk -v K=$K '$1==K&&$2=="True"&&$3==2&&$4=="True"{print $5}')
python3 enc2.py $n $T core$n.cnf "$P"
kissat -q core$n.cnf > core$n.model || true
python3 dec.py core$n.model core$n.cnf.map > core$n.core
{ cat core$n.cnf.pre; echo; cat core$n.core; } > core$n.boundaries
python3 export.py $n core$n.boundaries core$n.moves
python3 ../check.py $n core$n.moves
