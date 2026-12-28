# Sharp reliability bounds for an alignment column from its pair probabilities

The input is a set of pairwise probabilities that selected positions in a reported column truly align. The partition of these positions induced by a complete alignment gives a finite linear program for compatibility and for sharp intervals for joint events. Examples include the probability that the selected residues occupy one true column and the probability of reaching a threshold number of correct pairs. The lower all-correct endpoint has a cut formulation. With equal pair marginals, the attainable counts on either side of the threshold give explicit endpoints.

ProbCons motivates the question in [Estimating column reliability, p. 339](https://doi.org/10.1101/gr.2821705). [ZORRO](https://doi.org/10.1371/journal.pone.0030288) gives a guide-tree-weighted scalar score. The partition-law bounds use the same kind of marginal input to constrain joint-event probabilities.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact linear programs and recurrence checks](checks/verify.py) and [alignment and relabeling oracle](checks/oracle.py)
- [Lean scope](LEAN.md), [source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

```sh
python3 -B checks/verify.py
python3 -B checks/oracle.py
python3 -B checks/build_archive.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
