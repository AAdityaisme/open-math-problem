# Sources for kimberling-gaps.tex

Updated: 2026-12-13. Every reference in the paper's bibliography, with the URL opened on 2026-12-13 (curl from the box, read-only; at most one OEIS request per second). "Metadata" means the title, authors, date and DOI/venue in the paper were taken from that page.

## Bibliography entries (12)

| Key | Reference as cited | URL(s) opened 2026-12-13 | What was read |
|---|---|---|---|
| OEIS | OEIS Foundation, The On-Line Encyclopedia of Integer Sequences | https://oeis.org/A325417 and https://oeis.org/<A-number> for A325444, A325445, A325494, A325495, A325496, A325497, A325518, A325519, A325520, A325521, A325522, A325523, A325524, A325525, A325526, A325527, A325528, A325529, A325530, A325531, A325532, A325533, A325541, A325542, A325498, A325499, A325419, A077477, A325425, A325427, A325429, A325462, A325464, A325440, A325442, A325539 | Name, data, offset, comment ("Conjecture: ..."), author line of each; no entry has a proof or a link to one. Guide table in A325417 |
| Repo | Aaditya Sharma, open-math-problem, GitHub repository, commit f0c8505810e106b7df39830c7d466a9073f88ef0 | https://github.com/AAdityaisme/open-math-problem (via `gh api repos/AAdityaisme/open-math-problem`: public, default branch main); https://github.com/AAdityaisme/open-math-problem/tree/f0c8505810e106b7df39830c7d466a9073f88ef0 (HTTP 200); `gh api .../commits/f0c8505` | Commit exists on origin/main; all 22 Lean files cited are identical to that commit (`git diff --quiet f0c8505`) |
| Lean4 | L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, CADE 28, LNCS, 2021, pp. 625-635 | https://doi.org/10.1007/978-3-030-79876-5_37 (Springer served a bot challenge); metadata from https://api.crossref.org/works/10.1007/978-3-030-79876-5_37; paper PDF https://lean-lang.org/papers/lean4.pdf (title page read) | Metadata (Crossref), title page |
| mathlib | The mathlib Community, The Lean mathematical library, CPP 2020, pp. 367-381 | https://arxiv.org/abs/1910.09336; https://api.crossref.org/works/10.1145/3372885.3373824 (doi.org page served a bot challenge) | Metadata |
| ZGL | D. Zinn, T. J. Green, B. Ludäscher, Win-move is coordination-free (sometimes), ICDT 2012, pp. 99-113 | https://arxiv.org/abs/1312.2919; https://api.crossref.org/works/10.1145/2274576.2274588 | Metadata and abstract |
| GMSCN | M. R. Gadelha, F. R. Monteiro, E. Steffinlongo, L. C. Cordeiro, D. A. Nicole, Beyond k-induction: learning from counterexamples to bidirectionally explore the state space, arXiv:1904.02501 | https://arxiv.org/abs/1904.02501 | Metadata and abstract |
| BLNOPW | Y. Bilu, F. Luca, J. Nieuwveld, J. Ouaknine, D. Purser, J. Worrell, Skolem meets Schanuel, arXiv:2204.13417 | https://arxiv.org/abs/2204.13417 | Metadata and abstract (Skolem conjecture = exponential local-global principle; certificates) |
| DP | M. Dhiman and R. Pandey, 2-adic obstructions to Presburger-definable characterizations of Collatz cycles, arXiv:2601.12772v1 | https://arxiv.org/abs/2601.12772v1; also https://arxiv.org/abs/2601.12772 (latest version has a different title and abstract, and no "ghost") | v1 metadata and abstract ("ghost cycle") |
| DPS | L. Dvořáková, E. Pelantová, J. Shallit, On a sequence of Kimberling and its relationship to the Tribonacci word, arXiv:2510.11318 | https://arxiv.org/abs/2510.11318 | Metadata and abstract |
| FJ | R. Fokkink and G. Joshi, Anti-recurrence sequences, arXiv:2506.13337 | https://arxiv.org/abs/2506.13337 | Metadata and abstract |
| Ashburn1 | A. Ashburn, Kimberling's linear complementary equations: automatic structure and exact bounds, arXiv:2611.36931 | https://arxiv.org/abs/2611.36931 | Metadata and abstract |
| Ashburn2 | A. Ashburn, Discrepancy of the words floor((2n+k)r) - floor((n+k)r) - floor(nr) and twenty-two conjectures of Kimberling, arXiv:2611.36940 | https://arxiv.org/abs/2611.36940 | Metadata and abstract |

## Opened but not cited

| Source | URL | Why not cited |
|---|---|---|
| A. Ashburn, On three conjectures of Kimberling concerning the array floor(k phi^n) | https://arxiv.org/abs/2610.05776 | Two Kimberling-conjecture examples were enough |
| A. Kalmynin, Klarner's sequences have density 0 | https://arxiv.org/abs/2611.22034 | Different question (density of affine-map orbits) |
| J.-P. Allouche, F. M. Dekking, M. Queffélec, Hidden automatic sequences | https://arxiv.org/abs/2010.00920 | Does not mention these A-numbers |
| JIS home page and LaTeX style guide v1.89 | https://cs.uwaterloo.ca/journals/JIS/ , https://cs.uwaterloo.ca/journals/JIS/texrecs.tex | Format instructions, not a reference |
| JIS paper used as a template model | https://cs.uwaterloo.ca/journals/JIS/vol28.html , https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.tex | Template |
| MSC2020 | https://mathscinet.ams.org/msnhtml/msc2020.pdf | Codes 11B83, 11B75, 68V20 |

## Searches (2026-12-13)

- arXiv API (https://export.arxiv.org/api/query): `all:A325417`, `all:A325444`, `all:A077477`, `all:A325497`, `all:A325519`: 0 results. `all:Kimberling`: 25 results, none about these sets by title and abstract. `au:Ashburn`: 9 results, none mention these A-numbers in the abstract.
- GitHub issue/PR search of https://github.com/lefttosolve2/open-math-agents (`gh search issues --include-prs`): 0 hits for A325417 and each of the 21 A-numbers, and for A325418, A325420, A325422, A325426, A325428, A325521. Positive control: hits for A325498, A325499, A325524, A325525.
- Not searched: Google Scholar, MathSciNet, zbMATH (zbMATH served a bot challenge).
