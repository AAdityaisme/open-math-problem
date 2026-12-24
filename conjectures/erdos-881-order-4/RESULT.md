**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

someone else has it: order 4 (and order 3) of Erdős #881 was settled, answer no, by Xiao-Hui Yan, "Infinite deletions from asymptotic bases", arXiv:2612.11282v1, submitted 2026-12-07 15:18 UTC. I read the whole proof as a hostile referee, twice on the hardest lemma, and found no error. It is a 2-day-old preprint, not peer reviewed and not machine-checked. None of the brief's three outcomes (proof, partial, blocked) is mine to claim: the brief's pre-check ("if someone has settled k = 4, stop and report that") fired, so no original proof was attempted beyond the first analysis in NOTES.md.

Updated: 2026-12-09

## Statement

Erdős Problem #881 at order k = 4: is there a set A ⊆ ℕ with 0 ∈ A that is a minimal asymptotic additive basis of order 4 (A is one, and A ∖ B is not one for any infinite B ⊆ A) such that for every infinite B ⊆ A, A ∖ B is not an asymptotic basis of order 5? Such a set means the answer to #881 is no at k = 4.

## What the paper proves

Source read: the arXiv TeX source, saved at `scratch (not in this repository): erdos-881-order-4/dl-2612.11282/Yan_Infinite_Deletions.tex` (1,245 lines). Author: Xiao-Hui Yan, Anhui Normal University. This is the "Infinite deletions from asymptotic bases" item the brief listed as unread; the arXiv version claims far more than the dilation to k ≥ 17 that Guillabert and Camelo credit it for.

Theorem 1.1 there, in the paper's conventions (ℕ = positive integers; Σ≤h(A) = all sums of at most h elements of A): for every k ≥ 3 there is A_k ⊆ ℕ with Σ≤k(A_k) = ℕ, such that every infinite B ⊆ A_k contains a 3-element set D with infinitely many positive integers outside Σ≤k+1(A_k ∖ D).

For k = 4 the set is A_4 = {1} ∪ 2·A_3, where A_3 is the order-3 set.

**From that theorem to our Lean target** (my derivation, three lines, brute-force checked in `yan_checks.py`): put A = A_4 ∪ {0}. Exact 4-fold sums of A are {0} ∪ Σ≤4(A_4) = all of ℕ, so A is an asymptotic basis of order 4. For an infinite B ⊆ A, take D ⊆ B ∖ {0} from the theorem; then 5(A ∖ B) ⊆ {0} ∪ Σ≤5(A_4 ∖ D) misses infinitely many integers, so A ∖ B is not a basis of order 5, and (since 4-fold sums are among the at-most-5-fold sums) not of order 4 either. So A is minimal of order 4, 0 ∈ A, and no infinite deletion leaves a basis of order 5.

## The idea, and why it gets past what stopped us

Our design (and Guillabert–Camelo's) gives each single element b a private target n_b that A ∖ {b} cannot reach. At order 4 that forced b + c ∉ 2(A ∖ {b}) for every pair, which is a Sidon-type basis of order 3 (the brief's observation 1).

Yan's change: the target is private to a **triple** D of deleted elements, not to one element. An infinite B always contains a triple, so that is enough for #881. Three consequences:

1. **No Sidon set is needed.** The set only needs every element to lie in finitely many relations a + b = c + d with {a, b} ≠ {c, d}. Call a triple D *separated* if no such relation, and no chain of two, links two of its members. Then for each x at most one a ∈ D has a + x represented twice (Lemma 2.2(i)), so some a(x) ∈ D always has a(x) + x uniquely represented. This answers the brief's question "does the argument need a Sidon-shaped set at all": no.
2. **No filter is needed** (observation 2). New elements at a stage are nearly all multiples of a fresh prime q, a dense and highly structured set. Relations among new elements are harmless, because every old element p is alone in its residue class mod q: p + x = f + g with new terms is impossible mod q.
3. **Planting works with single elements** (observation 3). The planted integers are n − a(x) − x − y(x) and n + e_j − c₁ − c₂ − u_j − v_j, where the helpers y(x), u_j, v_j come from a lacunary set W fixed before n. The freedom that our Type 1′ groups lacked sits in W and in a selection lemma (a random subset of the multiples of q that avoids finitely many equations x = c, x − y = c, x + y = c).

Order 4 then follows from order 3 by doubling: a sum of elements of {1} ∪ 2·C that is odd and uses at most 5 terms corresponds to a sum of at most 4 elements of C (the paper's equation (5.1)).

## My referee pass

Full notes: `referee-yan-2612.11282.md` in this folder. Every step on the path to k = 4 was read and re-derived: Lemmas 2.1, 2.2, 2.3 and its remark, the definition of an admissible triple, Lemma 3.2 (assembly over stages), Lemma 3.1 (one stage; Steps 1 to 6 and Claims 1 to 3), and Section 5 (k = 3, then the dilation). I found no gap and no step that needed repair. I then re-derived the parts I trusted least a second time from the source (Step 1, Step 2, Claims 2 and 3 of Lemma 3.1), with the same verdict. One implicit reading is recorded in the notes (a helper that is also a multiple of q must be counted as a fixed term, not a variable); it is harmless.

Machine checks I ran (`yan_checks.py`, exhaustive on random small instances, all pass): Lemma 2.1 (140,000 cases), the dilation equivalence (360,000), both properties of separated triples (14,174 triples), the 0 ∈ A wrapper (1,500) and the full chain from "n ∉ 4(S ∖ D′)" to "2(n − 4) + 1 ∉ Σ≤5" (16,800).

Not checked by machine: Lemma 3.1 itself. Its constants are far too large to instantiate (Q₀ > 10⁵, then q > 10⁶·Q·(X + 1) at every stage), so the one-stage lemma rests on my reading alone.

## Confidence

About 90% that the k = 4 statement is correctly proved in the paper. The risk is a misreading of mine in Lemma 3.1, which is long and has three interleaved exclusion lists; the paper's own AI declaration says ChatGPT was used to develop and check the proof, and nobody else's review is on record.

## What this changes for the project (for the orchestrator; I changed nothing outside this folder)

- Orders 3 and 4 are no longer open. With Lee's k = 2, the answer to #881 is yes exactly for k ≤ 2 if the paper stands.
- Yan's theorem also covers k = 5 and k ≥ 6. Timeline from primary sources: arXiv v1 submitted 2026-12-07 15:18:53 UTC; our k ≥ 6 commit `9ab330e` is 2026-12-07 18:04:39 UTC; our k = 5 commit `54ad63b` is 2026-12-09. The ResearchGate copy predates the Guillabert–Camelo README edit of 12-07 that cites it; I could not read it (HTTP 403), so I do not know what that earlier version claimed.
- **Stale text that should not be posted as is.** `erdos-881/lower-orders-outreach-draft.md` says "Orders 3 to 5 are still open" (line 27), "only 3 and 4 are left" (line 38) and "3 and 4 still open" (line 41); its line 9 lists this very paper as unread. `conjectures/erdos-881-order-5/RESULT.md` calls orders 3 and 4 open. None of them cites arXiv:2612.11282. Any public claim about k ≥ 5 should cite it, and "first" should not be claimed for k = 5 or k ≥ 6 as existence results. I did not edit those files.
- Sequence on 2026-12-07 (UTC), from the arXiv API and the two git logs: 15:18 Yan's arXiv v1; 17:45 Guillabert–Camelo README credits the ResearchGate copy for k ≥ 18 by dilation; 18:04 our k ≥ 6 commit.
- What stays ours: the Lean-checked proof for k ≥ 6 (Yan's proof is paper only), and a different property. In our sets every single element b has its own unreachable target; in Yan's sets a deleted triple loses infinitely many integers. These are different properties, and I did not work out how they relate. Whether a single-element trap exists at order 3 or 4 is a question we posed, not Erdős's, and I did not settle it.
- The paper proof is ready for a Lean port by someone; I did not start one.

## Prior-art check, as run on 2026-12-09

- arXiv API, `abs:"asymptotic basis"` and related queries, December 2026: 2612.11282 (this paper), 2612.10868 (Chen, Ding, Zhang; Nathanson's x/h + O(1) problem, unrelated to #881), 2612.07791 (Guillabert–Camelo, k = 17), 2612.03800 (squares, unrelated).
- `gh search` for 881 in google-deepmind/formal-conjectures and lefttosolve2/open-math-agents (issues and PRs): nothing on k = 3, 4.
- max-otc/crx-erdos-881 (last commit 12-07), Svyable/erdos-881-k12 (12-08), FlareZ123/sniper, LainVs/conjecture-obstructions: nothing on k = 3, 4.
- erdosproblems.com/881: page fetched (HTTP 200); it shows 3 comments and 0 proof claims. Forum thread fetched and read: all three comments are from 2026-05-03 (an AI-generated claim of "no for every k ≥ 2" by Svyable, which contradicts the known k = 2 result; Bloom asks for AI disclosure; Sothanaphan reports major gaps). Nothing there about Yan's paper or about k = 4. Commenting is suspended.
- ResearchGate 418888726: HTTP 403, unread. The arXiv source is the version I refereed.
- Two web searches: neither surfaced the paper; the arXiv API did.

## Files

- `RESULT.md` (this file)
- `referee-yan-2612.11282.md`: the referee notes
- `yan_checks.py`: the brute-force checks; run with `python3 -I yan_checks.py`
- `scratch (not in this repository): erdos-881-order-4/NOTES.md`: working log, including my first analysis of an own route before the paper was found
- `scratch (not in this repository): erdos-881-order-4/dl-2612.11282/`: the paper's source as downloaded
