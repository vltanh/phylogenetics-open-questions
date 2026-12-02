# Direct profile-count priors and exact allocation updates for CAT

This draft addresses [`lartillot2004.2`](../../../questions/lartillot2004.2.json). It specifies the prior on the number of occupied CAT site classes directly and separately treats a prior on the total number of components. A shared backward count table proposes reallocations of any chosen set of sites. A likelihood-only Metropolis correction retains the original rate-normalized CAT pruning model.

The occupied prior is for a specified alignment length. The results include a criterion for realizing an occupied law via a finite total-count cap. The package provides a reference check of the allocation and likelihood formulas. Empirical mixing and predictive performance remain open.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact reference checks](checks/verify.py), run with `python3 checks/verify.py`
- [Lean and Palomar scope](LEAN.md)
- [Standalone source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Nicolas Lartillot and Hervé Philippe developed CAT and posed the question. The-Anh Vu-Le directed this work with OpenAI Codex assistance. The paper credits the preceding finite-mixture and partition formulas.
