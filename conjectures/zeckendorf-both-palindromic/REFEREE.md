# ACCEPT — A331192

The proof settles the full set equality. The classification of simultaneous palindromes is a substantive elementary result. Priority remains uncertain.

## Source and formal statement

Amiram Eldar’s [A331192](https://oeis.org/A331192) gives the following comment, reproduced from the supplied RESULT.md and checked against the entry.

> Apparently union of numbers of the form F(2*k - 1) - 1 (k > 0) and numbers of the form 2 * F(2*k - 1) - 4 (k > 1), where F(m) is the m-th Fibonacci number.

The entry intersects [A094202](https://oeis.org/A094202) and [A331191](https://oeis.org/A331191). For positive inputs the Lean predicates match [A014417](https://oeis.org/A014417) and [A104326](https://oeis.org/A104326). Words start with 1, retain trailing zeros and exclude 11 and 00 respectively. The latter is the dual or lazy representation. Weights from the right are F(2), F(3), F(4), … = 1, 2, 3, … . Reversal compares every digit. The only literal encoding difference is zero, displayed as 0 and encoded as [] in Lean. Both are palindromes. Both parent palindrome sequences include zero.

The two existence and uniqueness theorems justify using existential witnesses. At line 613, A331192_eq has no premises and proves both inclusions by extensionality. The bounds are exact. At the least allowed indices the subtractions give 1 − 1 and 4 − 4, so natural subtraction loses nothing.

The local and main Lean files compared byte-for-byte equal. No sorry, admit, native_decide, axiom declaration, unsafe or implemented_by appeared. The supplied log lists only propext, Classical.choice and Quot.sound for all three theorems. I did not rerun Lean.

## Paper proof

No gap found. In §2 the leading zero created by each expansion extends the next gap on the left. Each B starts with 1, so even blocks ending in 0 create no forbidden boundary. The last leading zero is discarded. Uniqueness then identifies the dual word.

The key step in §3(d) is equal block length at opposite ends. After removing the two outer blocks, mirrored inner gaps give identical blocks, which must therefore be self-reversing. This argument also covers a single central block. Only B(2) works. The empty gap list gives 1, and the isolated gaps 2 and 5 give 6 and 22. The even-index Fibonacci sum and the last recurrence in §4 check out. The surviving long second family starts at k = 5 with 64.

## Prior work

No earlier proof surfaced in web searches by identifier or by representation names. The [Zenodo API query](https://zenodo.org/api/records?q=A331192) returned zero records.

[Shallit §6](https://arxiv.org/pdf/2305.02672) studies base-φ expansions across a radix point. [Walnut’s Fibonacci-word examples](https://cs.uwaterloo.ca/~shallit/Papers/part1e.pdf) test reflected positions in factors of an infinite word. Neither identifies the two finite digit words here. [Automata for Fibonacci representations](https://arxiv.org/abs/2309.02765) supply useful machinery, but recognizing legal expansions alone does not test arbitrary reversal. For instance, restricting greedy palindromes to words of the form 10ⁱ10ʲ1 with positive i,j forces i = j, a nonregular condition. The simultaneous restriction is the substantive extra step.

I attempted shallow clones of all 62 repositories in the supplied list. In 60 default-branch snapshots, case-insensitive git grep for A331192 (including underscore and hyphen variants) or Zeckendorf within 60 characters of “palindrom” in either order returned no matches. These include markprizmic1-source, joaquimmj, IvanGrigin and wj2007123/oeis-walnut-proofs. The seqforge-results remote had no HEAD. A separate clone of [trureturing](https://github.com/the-omega-institute/trureturing) returned three files about Frid’s palindromic decomposition of Fibonacci-word prefixes. There the Zeckendorf digits encode a prefix length.

The remaining repository, google-deepmind/formal-papers-2026, succeeded on retry with a 512 KiB blob filter. The same search over available Lean, Markdown, TeX and plain text files found no match. Large omitted files, unindexed work and differently phrased results limit the priority claim.
