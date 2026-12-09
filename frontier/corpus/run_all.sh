#!/bin/sh
# Rebuild the whole map from a snapshot of github.com/lefttosolve2/open-math-agents.
# Usage: sh run_all.sh SNAPSHOT_DIR TABLE_DIR      (SNAPSHOT_DIR has proofs/ statements/ reductions/)
# classify.py and named_hubs.py also read the site catalogue in ../lts/tree (extra2.json, catalog.json) and
# ../lts/unclaimed_ids.json; refresh those for a new week. The Hardin experiment is separate (bottom).
set -e
S=$1; T=$2; cd "$(dirname "$0")"; mkdir -p "$T"
python3 build_table.py "$S" "$T"                     # ~10 min for 125,000 Lean files
python3 map_stats.py "$T"   > "$T/map_stats.txt"
python3 graph.py "$T"       > "$T/graph.txt"         # AND-OR graph of reductions
python3 hubs.py "$T"        > "$T/hubs.txt"          # shape of open leaves, shared leaves, named hubs
python3 whatif.py "$T"      > "$T/whatif.txt"        # what closes if a hub is proved
python3 named_hubs.py "$T"  > "$T/named_hubs.txt"
python3 classify.py "$T"    > "$T/oeis_class.txt"    # OEIS conjectures by statement shape, kind, conjecturer
python3 clusters.py "$T"    > "$T/clusters.txt"      # template families
python3 skolem_scan.py "$S" "$T" > "$T/skolem.txt"
python3 lrs_census.py "$T"  > "$T/lrs_census.txt"
python3 summary.py "$T"     > "$T/summary.txt"
# out-of-time prediction test (needs last week's table in this folder and this week's in t9/): python3 predict.py
# Hardin experiment: python3 oeis_scan.py; python3 hardin_check.py 5 4; python3 hardin_check_b.py 1100 4;
#                    python3 hardin_big.py validate 4; python3 hardin_big.py big 5; python3 hardin_mutation.py
