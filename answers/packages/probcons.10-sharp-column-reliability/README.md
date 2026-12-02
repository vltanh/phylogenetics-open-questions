# Sharp reliability bounds for an alignment column from its pair probabilities

This draft answers [probcons.10](../../../questions/probcons.10.json). A linear program over the partitions induced on one reported column gives the sharp probability interval for all its selected residues sharing a true column or for any specified fraction of its pairs being correct. It also detects pair marginals that cannot arise together under a common alignment law. The lower all-correct endpoint uses a smaller program over two-block cuts. A partition-count dynamic program gives sharp threshold bounds in polynomial time when all reported pair probabilities agree.

Sharpness uses only the in-column pair marginals. The underlying positional alignment law is otherwise unrestricted. The method makes no empirical calibration claim about the ProbCons pair HMMs. The general partition and cut programs are exponential in the number of nongap rows.

Related catalogue work solves two different tasks. The [ProbCons alignment-choice draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1126) optimizes expected alignment accuracy. The [MUSCLE5 draft](../muscle5.2-certified-column-coverage/README.md) certifies a stopping rule for sampling new columns. This package measures confidence in one already reported column.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational checks](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean status](LEAN.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Chuong B. Do, Mahathi S. P. Mahabhashyam, Michael Brudno and Serafim Batzoglou posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. A separate Codex agent checked the proofs.
