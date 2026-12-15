# Kimberling gap conjectures: X thread (post 1 + two replies)

Replace `@LEVENT_HANDLE` by picking Levent Alpöge from X's autocomplete; his handle is not verified.

## Post 1 · Attach [hook-10s.mp4](hook-10s.mp4)

~~~text
One rule just solved 11 open math conjectures in one go.

Inspired by @LEVENT_HANDLE: solve the mechanism, not the problem.

E.g. the greedy set S avoiding n ↦ 2n+1, 3n+1: 2n+1 is odd, 3n+1 ≡ 1 (mod 3), so n ≡ 0, 2 (mod 6) ⇒ n ∈ S ⇒ gaps ≤ 4.

All 21 proved in @leanprover 🧵
~~~

**Alt text**

A wall of 21 red question-mark cards under the words Unsolved since 2019. A yellow slash reading One rule cuts across, and 11 cards flip green at once while a counter runs to 11. The other 10 shake, then flip green one by one. The video ends on 21/21 solved, checked in Lean, Aadi Sharma. No sound.

## Reply 1 · Attach [ghost.png](ghost.png)

~~~text
The same split stalls on the other 10.

In one, runs are ≤ 5. Flip a single early choice (8 ∈ S ↔ 8 ∉ S), keep the greedy rule, and runs of 7 appear near n = 425, 1721, 6905, … forever.

So no proof can look only at a bounded window. Proved for 1 of the 10; a hunch for 9.
~~~

**Alt text**

Blue now means crossed out. From 425 to 433, the correct row has blue tiles at 425, 427, 429, 430, 433. With only tile 8 set wrong initially, the row has blue tiles at 425 and 433 with 7 blanks between them. This exceeds the limit of 5 and happens infinitely often.

## Reply 2 · no media (link card)

~~~text
Those 10 needed longer case analyses, all now machine-checked.

Paper (24 pp, with the AI-use statement) and the Lean files:
https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/paper/kimberling-gaps.pdf
~~~
