# Alphabet-independent Fitch accuracy on Yule trees

**Question:** `gascuel2010.2`. **Catalogue status:** Partial.
**Scoped result:** Claimed, subject to independent specialist review.
**Lean status:** All 10 finite and algebraic targets compile with the pinned toolchain and use only standard axioms. The Yule generator and cooperative ODE comparison remain in the manuscript.

For a Yule tree of arbitrary time horizon with speciation rate `lambda`, let a single character evolve according to **any finite-state continuous-time generator Q** with maximum total exit rate `mu`. If `lambda >= 36 mu`, Fitch maximum parsimony returns exactly the true root singleton with probability at least

    1 - (1 - sqrt(1 - 36 mu/lambda))/6  >=  5/6.

This bound is **uniform in elapsed time, alphabet size, and the choice of Q**, for accuracy averaged over the *unconditioned* Yule tree distribution. It is **not** a bound conditional on a fixed number of tips or a particular tree. It applies to the symmetric JC/HKY/GTR classes after translating their generators to the maximum total exit rate. It does not assert a sharp threshold or a converse. The numerical constant is optimal for the particular two-event rectangular comparison argument, not for the reconstruction problem.

## Contents

- [Three-page draft paper](docs/paper.pdf) and [Markdown source](docs/paper.md)
- [Prior work, selection and duplication audit](docs/selection-audit.md)
- [Exact and numerical verification record](docs/verification.md)
- [Lean-to-paper coverage and limitations](COVERAGE.md)
- [Lean finite algebra source](lean/YuleFitch/Finite.lean)
- [Palomar Challenge/Solution](lean/palomar/YuleFitch/Challenge.lean) and [metadata](lean/palomar/YuleFitch/formalization.yaml)
- [Research status](STATUS.md) and [submission instructions](SUBMISSION.md)

`python3 checks/verify.py` verifies 29,684 pointwise subset-event implications and 101 exact rational barrier cases, and numerically checks full subset-law ODEs for two, three and four states. The ODE integration is diagnostic, not proof. The source proof uses only the exact combinatorial implications and a classical comparison principle.

## Prior work

The original Gascuel–Steel (2010) Yule theorem exactly characterizes the symmetric binary case; Heyang Li (2011, Section 5.2) already derived symmetric multistate Yule differential recurrences. The later Gascuel–Steel (2020) general positive-rate-matrix result concerns a fixed time horizon as speciation rate tends to infinity. The present sufficient bound keeps the rate ratio finite and is uniform over **all** elapsed times. Existing PR #271 concerns deterministic trees with uniformly short individual branches; it does not subsume this Yule result. Publication novelty is provisional.

**Formalization limit:** the existing ten Challenge/Solution targets capture finite set inequalities and barrier algebra only; no end-to-end Lean theorem of the all-time Yule result is claimed. The complete manuscript and executable checker are in the submission source package.
