# The critical internal probability in the Jukes–Cantor quartet mixture

For each fixed admissible \(C\) and sufficiently small positive \(x\), the original Figure 2 equal mixture on \(T_1=12\mid34\) has one and only one internal edge probability at which the optimized homogeneous scores on \(T_1\) and \(T_3=14\mid23\) tie. They both beat \(T_2=13\mid24\) there. The proof compares all candidate edge probabilities, including boundary fits, over the entire internal probability range.

The exact value is a convergent power series in \(x^2\). Polynomial score equations select the analytic fit branches, and arithmetic and linear solves give the coefficients. At \(C=1/8\), the coefficients of \(x^2\) and \(x^4\) are \(1792/57\) and \(-73405119954944/43472636937\). An elementary closed form and the likelihood crossing at larger heterogeneity remain open.

## Source and prior work

- The exact-value question is on p. 116. Figure 2 specifies the mixture, Supplemental Theorem 1 gives the optimized likelihood equality, and Section 2.4 develops the leading-order comparison. [Štefankovič and Vigoda, paper and supplement](https://www.cs.rochester.edu/~stefanko/Publications-new/J11.pdf)

## Files and checks

- [Manuscript in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact verification](checks/verify.py) checks the symbolic normal signs for every admissible \(C\), the leading coefficient identity, and the benchmark next coefficient. [Coefficient calculator](checks/series.py) produces any requested number of initial terms for rational \(C\), for example `python3 checks/series.py 1/8 3`. The exact symbolic tools are pinned in [requirements.txt](checks/requirements.txt).
- [Lean proofs](lean/JcCritical/Main.lean) cover quartet probability normalization, the invariant separation bound, the crossing of the quadratic normal profiles, the grouped contrast ratio and the exact rational benchmark. The manuscript proves the analytic optimizer expansion, convergence and global likelihood ordering.
- [Comparator](lean/palomar/JcCritical/comparator.json), [Palomar metadata](lean/palomar/JcCritical/formalization.yaml), [standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.

Daniel Štefankovič and Eric Vigoda posed the question and gave the original example and leading-order methodology. The-Anh Vu-Le directed the investigation.
