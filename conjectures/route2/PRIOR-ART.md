# Route 2 prior art, per entry

Searched 2026-12-09 for all 30 pool entries plus their base sequences and siblings.

**Sources checked**
1. Each entry and its sibling and guide entries in the local OEIS data (`~/code/conjectures-scratch/oeisdata/seq`, clone of 2026-12-09): `%C`, `%H`, `%Y` lines, looking for proofs by Dekking, Shallit and others.
2. Left to Solve: `gh search issues --repo lefttosolve2/open-math-agents "<a-number lowercase>" --include-prs` for every pool entry, every base sequence (A325417, A325419, A077477, A325425, A325427, A325429, A325462, A325464, A325440, A325442, A325539 and their complements), and the morphic-word base entries. Raw output: `lts-search-a325.txt`, `lts-search-positions.txt`. Also searched "kimberling difference sequence" and "A325417" (0 hits).
3. github.com/cdev9/oeis-proof-notes: **returns 404** (repo absent or private on 2026-12-09); cdev9's only public repo is a fork of open-math-agents.
4. arXiv (API, sorted by date): author Ashburn, `all:Kimberling`, author Dekking, author Shallit, author Fokkink, plus id lookups 2610.04842, 2610.05776, 2611.36931, and the newer 2611.36940. Output: `arxiv-search-2026-12-09.txt`. Full text grepped for A-numbers: Ashburn 2610.04842, 2610.05776, 2611.36931; Fokkink–Joshi 2506.13337 ("Anti-recurrence sequences"); Allouche–Dekking–Queffélec 2010.00920 ("Hidden automatic sequences"). None of them mentions any pool entry. Fokkink–Joshi treat additive anti-recurrences (anti-Fibonacci and the Kimberling–Moses mex families), not the multiplicative avoidance sets of A325417. Ashburn 2611.36931 covers A297830–A298113 complementary equations; 2611.36940 covers the 2019 words floor((2n+k)r) − ...; neither touches A3254xx or A2851xx–A2863xx.
5. Web: two searches ("A325417 OR A325444 OR A325494 … least number not … proof"; "Kimberling Thue-Morse transform positions … morphism 0->10, 1->0011"). Only the OEIS pages themselves and unrelated Thue–Morse papers.

## Sub-family B: differences of greedy avoidance sets (guide A325417, May 2019)

Every one of these 21: no hit on Left to Solve for the entry or for its base sequence; no proof in the entry or its siblings; nothing on arXiv or the web. **Open.** (Results: `SUMMARY.md`; 11 of them proved and Lean-checked on 2026-12-09.)

Related prior art in the same guide, on **other** entries: Left to Solve merged Lean proofs of the gap conjectures for A325498 (differences of A036668, PR 2016), A325499 (differences of A325424, PR 2018) and A325525 (differences of A325432, PR 2022). Those are siblings listed in the A325417 guide, not pool entries. They show the method (a finite modular argument) is known in principle; it was not applied to the 21 entries below.

| Entry | Differences of | Conjectured set | Prior art |
|---|---|---|---|
| A325444 | A325417 (2a, 3a+1) | {1,2,3,4} | none found |
| A325445 | A325418 = complement | {1,2,3,4,6} | none found |
| A325494 | A325419 (3a, 2a+1) | {1,2,3} | none found |
| A325495 | A325420 = complement | {1,2,3,4} | none found |
| A325496 | A077477 (2a+1, 3a+1) | {1,2,3,4} | none found |
| A325497 | A325422 = complement | {1,2,3,4,6} | none found |
| A325518 | A325425 (2a, ⌊3a/2⌋) | {1,...,6} | none found |
| A325519 | A325426 = complement | {1,...,7} | none found |
| A325520 | A325427 (2a+1, ⌊3a/2⌋) | {1,...,6} | none found |
| A325522 | A325429 (3a, ⌊3a/2⌋) | {1,2,3} | none found |
| A325523 | A325430 = complement | {1,2,3,5} | none found |
| A325526 | A325462 (2a, 3a−1) | {1,2,3,4} | none found |
| A325527 | A325463 = complement | {1,2,3,4,6} | none found |
| A325528 | A325464 (2a, 3a−2) | {1,2,3,4} | none found |
| A325529 | A325465 = complement | {1,...,5} | none found |
| A325530 | A325440 (2a−1, 3a−1) | {1,2,3,4} | none found |
| A325531 | A325441 = complement | {1,2,3,4,6} | none found |
| A325532 | A325442 (2a−1, 3a) | {1,2,3} | none found |
| A325533 | A325443 = complement | {1,2,3,4} | none found |
| A325541 | A325539 (2a+1, 3a+2) | {1,2,3,4} | none found |
| A325542 | A325540 = complement | {1,...,7} | none found |

## Sub-family A: positions in morphic words (April–May 2017)

| Entry | Statement | Prior art | Verdict |
|---|---|---|---|
| A285160 | positions of 0 in A285159 (0-limiting word of 0→10, 1→0011); a(n)/n → 2 | Allouche–Dekking–Queffélec 2010.00920, Remark 1, prove A285159 is 3-automatic; they say nothing about frequencies. Dekking's OEIS comment only cites that. No LTS hit. | open |
| A285161 | positions of 1 in A285159; a(n)/n → 2 | same | open |
| A285163 | positions of 0 in A285162 (1-limiting word); a(n)/n → 2 | same | open |
| A285164 | positions of 1 in A285162; a(n)/n → 2 | same | open |
| A285965 | positions of 1 in A285963 ({11→0}-transform of Thue–Morse); a(n)/n → 5 | Left to Solve issue 191132 (opened 2026-12-04, still open) gives the exact argument in a comment: "11 has frequency 1/6 and 111 never occurs, so … zeros make up 4/5", which yields density 1/5 for the ones. No Lean proof. LTS disproved only the misprinted sibling A285964. | **dropped: argument already posted** (same treatment as the cdev9 case in the ledger) |
| A285971 | positions of 1 in A285969 ({0110→0}-transform); a(n)/n → 3 | complement of A285970, whose a(n)/n → 3/2 has a merged Lean proof on LTS (PR 24486, with an explicit bound |4a(n) − 6n| ≤ log2(4n+3)+6). Density 2/3 of zeros gives density 1/3 of ones in one line. | **dropped: one-line corollary of LTS PR 24486** |
| A286056 | positions of 0 in A286055 ({010→1}-transform); a(n)/n → 4 | complement of A286057, proved on LTS (PR 24700). | **dropped: corollary of LTS PR 24700** |
| A286065 | positions of 0 in A286064 ({0110→1}-transform); a(n)/n → 3 | complement of A286066, proved on LTS (PR 24499). | **dropped: corollary of LTS PR 24499** |
| A286338 | positions of 1 in A286336 ({1101→0}-transform); a(n)/n → 3 | complement of A286337, proved on LTS (PR 24557). | **dropped: corollary of LTS PR 24557** |

So sub-family A has only 4 open entries left (A285160/1/3/4), all with the same easy argument (every image block of 0→10, 1→0011 has as many 0s as 1s). Sub-family B has 21 open entries and is the one that can reach ten.
