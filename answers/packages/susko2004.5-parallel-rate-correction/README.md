# Diagnosing parallel rate variation and correcting JC distances from quartets

Partial answer to susko2004.5. Quartet Fourier moments identify the mean-product distortion caused by dependent terminal rate pairs without knowing which pairs are coupled. Dividing by those ratios restores an additive effective Jukes–Cantor tree metric. The method covers the original parallel two-terminal model and multiple independent pairs of coupled terminal edges.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference correction](checks/correct.py) and [exact checks](checks/verify.py)
- [Draft Lean targets](lean/ParallelRates/Results.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run the standard-library checks with Python 3.10 or newer.

    PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py

Use species_distances with aligned equal-length rows and nucleotides represented by integers 0 through 3. It takes one induced quartet per pair and returns effective distance and dependence-ratio estimates. The associated quartet check can fail on near ties or nonpositive empirical denominators. The manuscript describes a simultaneous interval procedure for this situation. The implementation returns unprojected estimates, which can vary with auxiliary taxa on finite data.

The model assumes JC69 and independent singleton edges or two-terminal blocks. Correlated internal edges, larger coupled groups and the original protein datasets remain open. Seven draft Lean proofs are unfinished. Compilation and Comparator were deferred.

Edward Susko, Yuji Inagaki and Andrew J. Roger posed the question. James Lake developed the linear quartet method. The-Anh Vu-Le directed the research. OpenAI Codex developed the correction, manuscript, checks and Lean statements.
