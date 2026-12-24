# ACCEPT — A309252

[Live entry](https://oeis.org/A309252/internal) has offset 1,2 and seeds 1,2.
Lean checks exactly indices 1 through n for both the candidate and its absolute
integer difference from a(n). Zero fails because its difference is a(n).
The candidate and difference may coincide. This matters already at 8 → 4.
`a_isLeast` rules out an empty-set fallback for sInf. The iff covers every
n ≥ 1, including the separate exception 1 and exponent zero (n = 4).

The base M = 7 gives precisely {1,2}. Below t+3, differences 1 and 2
exclude candidates above t. At or below t the filled class excludes 2M
modulo 3 and reflection excludes multiples of 3. In the remaining class
both candidate and difference must be at least M−3. Their sum t ≤ 2M−6
forces equality throughout. Otherwise t+3 extends exactly one class by one term.
At equality M−3 extends the old M class from M−6. For M′ = 2M this is
the new 2M′ class, while the untouched class ends at 2M−6 = M′−6.
The next index M−2 is exactly M′/2−2, so consecutive blocks partition
the indices from 2 onward. No gap in the induction or converse.

Source scan found no sorry, native_decide, axiom declarations, unsafe,
implemented_by or extern. Only #print axioms queries matched “axiom”.
No Lean build or independent axiom-output verification. check.py passed at 1,000.

No prior proof surfaced. Israel’s [table](https://oeis.org/A309252/b309252.txt)
is the sole entry link. [A001651](https://oeis.org/A001651) and
[A005408](https://oeis.org/A005408) list nonmultiples of three and odds,
respectively, with no A309252 reference. GitHub code searches for A309252
returned no hits in lefttosolve2/open-math-agents, HorneSci/oeis-proofs
or lean4human. Sampled lean4human repository names matching greedy,
difference, Israel or Wilson showed no match. Local trureturing git grep
found no A309252 and unrelated “absolute difference” paths.
These searches cannot establish priority.
