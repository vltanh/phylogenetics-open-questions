# Weighted maxZ on phylogenetic trees

This draft advances **ahola2006.2 (2006)**: incorporating phylogenetic sequence weights into the maxZ alignment-conservation score. It gives the exact null covariance correction for a known homogeneous stationary reversible tree model and fixed nonnegative weights.

**Main result.** One scalar effective sample size works for **every residue scoring direction** exactly when the model is equal-input (F81 on DNA), or every positively weighted pair of taxa has zero distance. This covers arbitrary finite tree sizes, nonclock trees, unequal weights and nonuniform stationary frequencies. A particular scoring matrix can still admit one scalar outside that class; the paper gives its exact criterion.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Proof library](lean/WeightedMaxZ/Main.lean), [independent Challenge](lean/palomar/WeightedMaxZ/Challenge.lean), and [matching Solution](lean/palomar/WeightedMaxZ/Solution.lean).
- [Reference implementation](checks/weighted_maxz.py) and [example input](checks/example.json).
- [Source and novelty record](SOURCES.md), [verification record](VERIFICATION.md), and [submission instructions](SUBMISSION.md).

## Results

For weights \(w_i\) and leaf distances \(d_{ij}\), let

\[
F_w(r)=\sum_{i,j}w_iw_j e^{-r d_{ij}}.
\]

In a supplied reversible spectral basis, each mode has its own factor \(F_w(\lambda_k)\). Expanding the actual joint residue probabilities gives the covariance of every weighted scoring row. The factor is strictly decreasing whenever two positively weighted taxa have positive distance, yielding the complete scalar criterion. Explicit generator reconstruction identifies the single-rate class as equal-input.

The smallest and largest modal factors give sharp variance bounds, attained by scoring eigenfunctions. A two-number tree recurrence evaluates each factor in linear time, avoiding the quadratic distance table. After the spectral decomposition, all distinct-rate factors cost \(O(nr)\) real operations. The Lean proof gives an exact operation counter.

An explicit four-state example has two unit-variance contrasts with weighted variances **3/4** and **5/8**, while every residue-indicator row has the common multiplier **2/3**. Thus an all-direction impossibility must not be interpreted as impossibility for every particular scoring matrix.

## Scope and formal status

This is **partial progress** on the original question. It supplies null second moments and an evaluator. It does not establish maxZ p-values, empirical alignment improvement, or a best weighting rule. The tree/model and weights are supplied; weights chosen from the tested column need additional analysis.

The paper and **20 Palomar targets** use the same explicit finite definitions and proofs. The spectral-basis and joint-kernel input is stated in full; the ordinary CTMC-to-spectral reduction is background. Lean sources were reviewed without compilation, as requested. They are **uncompiled proof drafts**, with no claim of kernel verification, Comparator/NanoDa execution, human review, or external submission.

## Reproduce

    python checks/verify.py
    python checks/independent_hidden_states.py
    python checks/weighted_maxz.py checks/example.json
    python lean/scripts/sync_challenge_defs.py --check

The prototype and its numerical smoke check require NumPy. The independent hidden-state audit uses only Python's standard library. Exact checks passed on 591 weighted trees, 1,773 direct-distance pair sums, 73,875 spectral-envelope certificates, and an independently enumerated 1,024-assignment reversible DNA model.

To build the manuscript:

    cd docs
    pdflatex -interaction=nonstopmode -halt-on-error paper.tex
    pdflatex -interaction=nonstopmode -halt-on-error paper.tex

Lean replay commands, not executed in this work:

    cd lean
    lake exe cache get
    lake build
    lake env lean scripts/Audit.lean
    lake env lake comparator --config=palomar/WeightedMaxZ/comparator.json

## Credits

The-Anh Vu-Le requested and directed the research. OpenAI ChatGPT agents developed the draft, proofs and implementation; the coordinating agent independently checked the mathematics and supplied the hidden-state probability audit. Published GLS, effective-sample-size and sequence-weighting work is credited in the paper. No expert endorsement is implied.

Apache-2.0, as in the repository.
