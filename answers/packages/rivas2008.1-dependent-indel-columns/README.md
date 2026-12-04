# Dependent indel columns with an exact likelihood

This package answers [rivas2008.1](../../../questions/rivas2008.1.json), the
proposal by Elena Rivas and Sean Eddy to relax column independence in their
gap-extended alignment likelihood. It constructs insertion-origin runs and
independent edge-specific deletion runs on a finite rooted tree. It preserves
the geometric root-length prior and, in the independent pairwise restriction,
the native joint ordered-alignment law. The probability of an observed word
sums all invisible runs, including runs at either end.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex) give the model, proof,
  running times, and an observable dimension lower bound.
- [Likelihood implementation](code/likelihood.py) provides exact rational
  pruning, hidden-column closure and certified tensor-product truncation.
- [Source audit](RESEARCH_NOTE.md) explains the relationship to the source
  and to earlier and later work.
- [Draft Lean and Palomar metadata](lean/palomar/IndelColumns/formalization.yaml)
  describe the eight declarations and seven remaining proof gaps.
- [Standalone archive](palomar-source.zip) includes the manuscript, verifier,
  draft Lean project, metadata and pinned dependency manifest.

Use Python 3.10 or later and run the exact synthetic checks from this
directory with the command below. They use the standard library.

    python -B checks/verify.py

Lean and Comparator execution are deferred. The fixed-alignment model
treats insertion and deletion tracts at the endpoints of tree edges.
Inference within elapsed branch time and neighboring-residue substitution
models are outside the scope of the result.

The-Anh Vu-Le directed the work. OpenAI Codex developed the arguments,
code and draft formalization. Elena Rivas and Sean Eddy are credited for
posing the question and for the original gap-extended model.
