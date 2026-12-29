# Finite-alphabet word and generator identifiability

In the state-blind insertion and deletion process with a fixed nonempty root word, first-symbol probabilities at specified lengths give a mixed transition row for each ancestral position. Under equal-input substitution with known nondegenerate refresh composition, the position rows identify the word and scaled substitution rate. Under reversibility with a full-support stationary law and every symbol represented in the root, the same observations recover the unknown stationary distribution and scaled generator. Pairwise length laws recover the scaled rooted metric.

[Manuscript](docs/paper.pdf) · [Source and proof review](docs/RESEARCH.md) · [Standalone archive](SUBMISSION.md)

The Python reference uses exact rational arithmetic to recover the finite rows and label small alphabets by comparing assignment products. The checks use abstract synthetic symbols.

~~~sh
python3 -B checks/verify.py
sha256sum -c submission.zip.sha256
~~~

The [Lean project](lean/AlphabetWord/Verified.lean) verifies the polynomial inverse, diagonal product criterion, and equal-input coordinate condition.
