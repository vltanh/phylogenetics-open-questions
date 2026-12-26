# Normalized distance for signed breakpoint medians

**Partial.** Two of the three parameters proposed by Gramm in 2003 give single-exponential algorithms. For $k$ input genomes and total-distance budget $d$, the published Algorithm BM takes $O(kn\exp(4d\log k/k))$ time. This proves fixed-parameter tractability for $d/\sqrt k$ and $d/\log k$. A polynomial input-candidate test extends FPT to $d/f(k)$ for every effectively sublinear denominator $f$.

At the average-distance endpoint $d/k$, the existing running-time expression gives XP. We prove its second-order expansion, which identifies the obstruction to obtaining an FPT bound from that expression alone. An FPT algorithm or parameterized hardness proof for $d/k$ remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

## Prior work

Gramm and Niedermeier introduced Algorithm BM and proved fixed-parameter tractability in the unnormalized sum. The dissertation identifies the exact branching equation and reports numerical evidence for the two lighter normalizations. The 2024 study by Cunha, Sau and Souza gives total-distance kernels, and the 2025 algorithm of da Silva, Jamshidpey and Sankoff uses a different enumeration. Searches of the draft index and open and closed PRs found no existing package for this question. [Gramm, §§7.3 and 9.4](https://d-nb.info/973911271/34) · [Algorithm BM](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128) · [2024 kernels](https://doi.org/10.1186/s13015-024-00269-z) · [2025 enumeration](https://doi.org/10.4230/LIPIcs.WABI.2025.18)

## Reproduce

Use Python 3 and the pinned Lean toolchain.

~~~sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
~~~

The numerical check brackets 3,195 roots through $k=10^{200}$ and tests the input-candidate rule on 1,215 signed breakpoint-median profiles.

## Formalization

Seven public statements compile. The audit inspected 46 declarations and found only standard Lean axioms. The Palomar Challenge specifies the tasks, and the Solution and library contain no proof placeholders.

| Result | Coverage |
| --- | --- |
| 1 | Two-sided root bounds and explicit single-exponential upper bounds for all three lighter scales. |
| 2 | The large-profile input-candidate lemma and the computable size cutoff on the remaining cases. |
| 3 | A finite squeeze and the full second-order asymptotic for the logarithm of the branching base. |

The paper applies Gramm’s published Algorithm BM runtime to the verified equations and explains the FPT and XP consequences. [Palomar package](lean/palomar/NormalizedBreakpoint) · [Credits](docs/CREDITS.md)
