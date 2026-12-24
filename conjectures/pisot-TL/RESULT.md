# pisot-TL: ten Pisot recurrences proved in Lean (2026-12-21 PT)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Verdict.** Eight entries look like clean wins. The two #15 entries are proved too, but follow almost at once from
theorems Ekhad–Sloane–Zeilberger already printed; I recommend **not** counting those two.

| entry | sequence | statement proved, for all n | status |
|---|---|---|---|
| [A020736](https://oeis.org/A020736) | L(5,8) | a(n)=3a(n−1)−3a(n−2)+2a(n−3)−a(n−4) | new |
| [A020750](https://oeis.org/A020750) | T(5,9) | a(n)=2a(n−1)−2a(n−4)+a(n−5) | new; Salem case, the strongest one |
| [A020745](https://oeis.org/A020745) | T(3,5) | Barker g.f. | new |
| [A020749](https://oeis.org/A020749) | T(5,8) | a(n)=2a(n−1)−a(n−2)+a(n−3)−a(n−4) | new, but it is A020745 shifted by one |
| [A019489](https://oeis.org/A019489) | strict T(3,7) | Barker g.f. | new |
| [A019494](https://oeis.org/A019494) | strict T(4,10) | Barker g.f. | new |
| [A018923](https://oeis.org/A018923) | strict T(16,32) | Barker g.f. | new |
| [A022039](https://oeis.org/A022039) | strict T(8,65) | Barker g.f. | new |
| [A010920](https://oeis.org/A010920) | T(3,13) | a(n)=5a(n−1)−3a(n−2), and g.f. | near-corollary of a printed theorem |
| [A048580](https://oeis.org/A048580) | L(3,10) | a(n)=4a(n−1)−2a(n−2), and g.f. | near-corollary of a printed theorem |

**Why the last two are weak.** [oPisot1.txt](http://sites.math.rutgers.edu/~zeilberg/tokhniot/oPisot1.txt) proves the same
recurrences for the nearest-integer sequences E(3,13) (Theorem 24) and E(10,34) (Theorem 180, the tail of L(3,10)).
Passing to floor or ceiling only needs the sign of the residual, 3^n or −2·2^n.

## The five checks
1. [x] **Published as open.** "not known to hold in general": A020736, A020749, A020750, A048580. "Empirical g.f." (Colin Barker):
   A020745, A019489, A019494, A018923, A022039. "Empirical" (Librandi, Barker): A010920.
2. [x] **Open today, with one caveat (below).** Searched 2026-12-21 PT.
3. [x] **Whole statement.** Every n from the first index where the recurrence makes sense.
4. [x] **Lean.** `PisotTL.lean`: 0 errors, no `sorry`, no `native_decide`; all 17 printed theorems use only
   propext, Classical.choice, Quot.sound.
5. [x] **Statement match.** Table below. Terms agree with the OEIS b-files, and the recurrences were re-checked to n = 2000 in Python.

## Openness: what was opened
- **ESZ** arXiv:1609.05570 and its output files: the paper says it "will not consider the limiting cases r = 0 or r = 1 (that is, T(x, y) and S(x, y))",
  though "analogous arguments, somewhat more subtle, can be applied to them also" (a method remark, no proof for any entry);
  its printed theorems are for nearest-integer sequences, none for these eight.
- **Boyd 1993** (full text of the annotated version, from the Wayback capture): none of the ten entries is proved.
  It says the family T(a, a²+1), which contains T(8,65), was only observed experimentally. **Boyd 1979:** opened in part, no floor sequences.
- **Boyd 1977 and 1986: not read.** Per their titles they concern nearest-integer Pisot sequences.
- **Left to Solve:** no statement, proof or PR for any of the ten (local index and live search).
- **trureturing mirror** (fetched today), formal-conjectures, snapss-dev, cdev9: none.
- **Others' proofs that removed targets:** KalleNikula-Gill/math-results has A018914, A018920, A048587;
  tahahhsr-code has A048585, A048588, A048589, A048590, A048591, A048592.
- **Dropped:** A020727 and A021001. From their second term they are E(7,24) and E(9,40), i.e. ESZ territory.
- **Caveat:** [charlesreid1/pisot-recurrences](https://github.com/charlesreid1/pisot-recurrences) (2026-11-19) is titled "Proving the A018922
  recurrence and 14 sibling Pisot T(x,y) recurrences" but the repo is **empty**. The 14 siblings are not named and may include
  A018923, A019489, A019494 or A022039. Nothing is published there today; recheck before announcing.

## Source vs Lean
| source | Lean |
|---|---|
| T(x,y): a(0)=x, a(1)=y, a(n)=floor(a(n−1)²/a(n−2)) (A008776) | `pisotT x y`, `⌊(a (n+1) : ℚ)^2 / a n⌋` |
| L(x,y): the same with ceiling | `pisotL x y`, `⌈…⌉` |
| "a(n+2) is the greatest integer such that a(n+2)/a(n+1) < a(n+1)/a(n)" | `IsStrictT x y a`, with `IsGreatest {m : ℤ \| (m:ℚ)/a (n+1) < a (n+1)/a n} (a (n+2))` |
| recurrence | `A……_recurrence`, index shifted so n ranges over all of ℕ |
| g.f. P/Q | `A……_gf`: `mk a * Q = P` in `PowerSeries ℤ` |

For the strict entries `A……_iff` also shows that exactly one sequence satisfies the definition, so nothing is vacuous.

Not done: no second referee. Scripts: `/Users/aadi/code/conjectures-scratch/pisot-TL/`.
