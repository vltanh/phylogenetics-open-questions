# Certified split refinement with StrAl vector scores

This draft answers the constructive request in **dalli2006.2**. Supply a
progressive alignment and the base-pairing probabilities used for each
input row. The refiner tries row splits and accepts only strict gains in
the fixed projected affine sum-of-pairs score. It reports a certified bound
on the remaining gain for each split in the final alignment.

Run from this directory with Python 3.10 or later.

    python checks/demo.py checks/example.json --exact
    python checks/verify.py

The included synthetic example starts at the optimum of the historical
profile surrogate for one split. Its fixed projected score rises from
−13 to 4 in two accepted moves, and all singleton splits are certified
locally optimal at the end.

Input rows are labeled objects with an aligned string and optional pairs.
Each pair record has two zero-based residue indices and a rational
probability. Probabilities are condensed once using the StrAl three-vector
formula. The JSON may set the structure weight alpha, open, extend,
free_ends and use_unpaired. The default substitution scores are the
simpler nucleotide scores in the paper. The optional substitution array
supplies symmetric letter-pair entries with rational scores, with
unlisted entries zero. Supply splits as a list of row-name lists or use the
default singleton cuts.

--depth sets the allowed lookbacks and may be repeated. --exact includes
the input-driven sufficient lookback, which may be expensive on heavily
gapped profiles. Every mode accepts only strict true-score gains. When the
history cap is inconclusive, the report gives a nonzero remaining-gain
bound. All score comparisons are exact on rational inputs.

- [Draft paper](docs/paper.pdf), [TeX](docs/paper.tex), [source audit](SOURCE_AUDIT.md)
- [Refinement and scoring](checks/refine.py), [demo](checks/demo.py), [checks](checks/verify.py)
- [Lean model](lean/StrAlRefine/Defs.lean) and [draft statements](lean/StrAlRefine/Main.lean)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean toolchain is pinned to leanprover/lean4:v4.37.0-rc1 and Mathlib to
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Seven proof bodies have explicit
placeholders. Lean and Comparator were deferred. Historical StrAl
integration and biological speed and accuracy studies remain open.

Deniz Dalli, Andreas Wilm, Indra Mainz and Gerhard Steger posed the
question. The-Anh Vu-Le directed the work. OpenAI Codex developed the
theorems, exact refinement, checks, paper and draft Lean source.
