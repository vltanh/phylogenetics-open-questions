# The critical internal probability in the Jukes–Cantor quartet mixture

For each fixed admissible \(C\) and sufficiently small positive \(x\), the original Figure 2 equal mixture on \(T_1=12\mid34\) has one and only one internal edge probability at which the optimized homogeneous scores on \(T_1\) and \(T_3=14\mid23\) tie. They both beat \(T_2=13\mid24\) there. The proof compares all candidate edge probabilities, including boundary fits, over the entire internal probability range.

The draft determines the exact value as a convergent power series in \(x^2\). It gives an explicit leading coefficient for all \(C\), two finite polynomial score systems selecting the analytic fit branches, and a recursion for every subsequent coefficient using only arithmetic and linear solves. At \(C=1/8\), the first two coefficients are \(1792/57\) and \(-73405119954944/43472636937\), for \(x^2\) and \(x^4\) respectively. The small-heterogeneity regime is the regime of the source's Theorem 1. A finite elementary expression and larger heterogeneity remain open here.

## Source and prior work

- The exact-value question is on p. 116 of the journal paper. Its Figure 2 and Supplemental Theorem 1 specify the generating mixture and the optimized likelihood equality. Section 2.4 of the supplement gives the leading-order method. The present proof controls the exact analytic crossing and the rest of the internal probability range. [Štefankovič and Vigoda, main text and supplement](https://www.cs.rochester.edu/~stefanko/Publications-new/J11.pdf)
- The earlier simulation example established the practical relevance of heterotachy. The companion theoretical paper develops related local optimality tools. The earlier five- and four-taxon examples do not supply an exact series for this JC crossing. [Kolaczkowski and Thornton](https://doi.org/10.1038/nature02917) · [Štefankovič and Vigoda, detailed companion](https://arxiv.org/abs/q-bio/0609038)
- Exact-ID and semantic searches of the repository and open and closed PRs found no previous JC exact-value package. The related CFN question has an explicit equality by leaf-swap symmetry, a different mechanism from the JC crossing. Generic quartet likelihood computational work in PR #1023 also uses CFN. [CFN follow-up](https://github.com/vltanh/phylogenetics-open-questions/pull/1308) · [PR #1023](https://github.com/vltanh/phylogenetics-open-questions/pull/1023)

## Files and checks

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact verification](checks/verify.py) checks the symbolic normal signs for every admissible \(C\), the leading coefficient identity, and the benchmark next coefficient. [Coefficient calculator](checks/series.py) produces any requested number of initial terms for rational \(C\), for example `python3 checks/series.py 1/8 3`. The exact symbolic tools are pinned in [requirements.txt](checks/requirements.txt).
- [Lean definitions](lean/JcCritical/Defs.lean) and [seven draft statements](lean/JcCritical/Main.lean) express the analytic branch, recurrence, global uniqueness and benchmark. All seven proof bodies remain unfinished.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). The Lean project pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean elaboration, kernel verification and Comparator are deferred.

Daniel Štefankovič and Eric Vigoda posed the question and gave the original example and leading-order methodology. The-Anh Vu-Le directed the investigation. OpenAI Codex derived the exact series and likelihood comparison and prepared the draft and checks.
