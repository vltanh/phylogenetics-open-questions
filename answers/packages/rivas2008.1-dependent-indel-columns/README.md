# Dependent indel columns with an exact likelihood

Rivas and Eddy propose relaxing column independence in their
gap-extended alignment likelihood. This endpoint model gives
insertion-origin runs and independent edge-specific deletion runs on
a finite rooted tree. It preserves the geometric root-length prior
and recovers the published generative law in the independent pairwise
case. The likelihood of a supplied alignment sums all invisible runs,
including runs at either end.
[Question rivas2008.1](../../../questions/rivas2008.1.json)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex) present the construction,
  likelihood bounds and dimension obstruction.
- [Exact rational implementation](code/likelihood.py) computes the
  likelihood by pruning, hidden-column closure or certified truncation.
- [Research note](RESEARCH_NOTE.md) gives the connections to the published
  model and related work.
- [Verification](VERIFICATION.md) describes the exact checks and
  [Lean scope](lean/palomar/IndelColumns/formalization.yaml).
- [Standalone source archive](palomar-source.zip) and
  [SHA-256 checksum](palomar-source.sha256) include the pinned Lean project
  and Comparator interface.

Use Python 3.10 or later and run the checks from the package directory.

    python -B checks/verify.py
    python -B checks/independent.py

The model treats insertion and deletion tracts at the endpoints of tree
edges. Inference within elapsed branch time and substitution models
that depend on neighboring residues are outside its scope.

The-Anh Vu-Le directed the work. OpenAI Codex contributed the
mathematics, code and formalization. Elena Rivas and Sean Eddy posed the
question and developed the original gap-extended model.
