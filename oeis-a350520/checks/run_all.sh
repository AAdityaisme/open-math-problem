#!/bin/bash
# Reproduces every referee test.  Run from this folder.  Outputs go to out_*.txt here.
set -u
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
gcc -O3 -march=native -fopenmp -o search search.c
gcc -O3 -march=native -fopenmp -o search2 search2.c
gcc -O3 -march=native -fopenmp -o search_twist search_twist.c

# 1. the claim itself: collisions f(f) = g(g) over F_2
{ for n in 2 3 4 5 6 7 8 9 10; do ./search $n 0 1; done      # self-test: weak fingerprint, exact check does the work
  for n in $(seq 2 24); do ./search $n; done; } > out_search_small.txt 2>&1
./search2 28 1 > out_search28.txt 2> err_search28.txt
./search2 32 4 > out_search32.txt 2> err_search32.txt          # about 30 min on 8 cores, 4 GB

# 2. Theorem 1 itself: twisted collisions
{ for N in $(seq 2 25); do kmax=$(( 63 / N )); lim=$(( 26 - N )); [ $lim -lt $kmax ] && kmax=$lim
    for k in $(seq 1 $kmax); do ./search_twist $N $k; done; done; } > out_twist.txt 2>&1

# 3. lemmas
python3 test_basic.py > out_basic.txt 2>&1
MUTATE=1 python3 test_basic.py > out_basic_mutated.txt 2>&1    # must report failures
python3 test_direct.py > out_direct.txt 2>&1
{ for a in "1 3 8" "1 4 8" "1 5 8" "1 6 8" "1 7 8" "1 8 16" "1 9 6" "1 10 6" "1 12 4" \
           "2 2 8" "2 3 8" "2 4 8" "2 5 6" "2 6 4" "3 2 8" "3 3 8" "3 4 8" "4 2 8" "4 3 6"; do
    echo "### args $a"; python3 test_pairs.py $a; done; } > out_pairs.txt 2>&1
{ python3 test_compose.py 1 4 8 2 4 8; python3 test_compose.py 1 8 16 2 4
  python3 test_compose.py 2 2 8 2 4;   python3 test_compose.py 2 4 8 2 4; } > out_compose.txt 2>&1

# 4. larger fields: where does the proof stop on real counterexamples?
{ for a in "2 2" "2 3" "2 4" "2 5" "2 6" "2 8" "3 2" "3 3" "3 4" "4 2" "4 3" "4 4"; do
    python3 test_f4.py $a; done; } > out_f4.txt 2>&1
rm -f search search2 search_twist
