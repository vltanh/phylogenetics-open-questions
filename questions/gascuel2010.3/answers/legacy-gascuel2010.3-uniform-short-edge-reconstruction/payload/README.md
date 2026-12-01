# Uniform multistate Fitch reconstruction when every edge is short

**Result: Partial.** The finite-tree short-edge assertion of **gascuel2010.3**
is **Claimed**. The separate multistate Yule critical-ratio assertion is
not resolved here.

This addresses Conjecture 2.4 in Gascuel and Steel, *Inferring ancestral
sequences in taxon-rich phylogenies* (2010),
[DOI:10.1016/j.mbs.2010.07.002](https://doi.org/10.1016/j.mbs.2010.07.002).
The problem concerns ancestral root-state reconstruction on a known rooted
binary tree.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) ·
[Lean definitions](lean/ShortEdge/Defs.lean) ·
[Ordinary-accuracy proof](lean/ShortEdge/Accuracy.lean) ·
[Submission package](SUBMISSION.md)

## Main result

Consider any finite rooted binary tree and any finite alphabet. Each edge
may have its own arbitrary Markov transition matrix. Assume that **every
conditional row** changes state with probability at most `p ≤ 1/16`.
Descendant processes are independent conditional on their parent's state.
No symmetry, stationarity, reversibility or molecular clock is required.

For every true root state, Fitch reconstruction with uniform tie breaking
satisfies

\[
\Pr(\text{incorrect estimate})
\le \min\{4p,\ p+52p^2\}.
\]

The estimate is uniform in tree shape, height, number of leaves and alphabet
size. A two-leaf example has error exactly `p`, so the first-order coefficient
**1 is optimal**.

Two additional bounds describe the root Fitch set itself:

| Event | Probability bound |
| --- | --- |
| The set is not the correct singleton | `min(4p, 2p+43p²)` |
| The set excludes the true state | `14p²` |

The first-order coefficient **2** for failure of a correct singleton is also
optimal: a two-leaf example has error `2p−p²`. That singleton bound gives a
guarantee for every tie rule that respects a singleton; the stronger bound
with leading coefficient 1 concerns uniform tie breaking.

For the symmetric `r`-state Poisson model, an edge of expected-substitution
length `ℓ` changes state with probability at most `ℓ`. Consequently, if
`ℓ+` is the longest edge and `ℓ+ ≤ 1/16`, ordinary accuracy is at least

\[
1-\min\{4\ell_+,\ \ell_++52\ell_+^2\}.
\]

For all `ℓ+ ≥ 0`, the bound `accuracy ≥ 1−16ℓ+` supplies a constant in the
original conjecture that is independent of the alphabet size. The threshold
`1/16` and the higher-order constants are sufficient bounds, not asserted
optimal.

## Proof and formal scope

The proof tracks failure of a correct singleton and exclusion of the truth.
Literal Fitch set operations give two coupled merge inequalities; an explicit
polynomial certificate preserves the rectangle `D ≤ 4p`, `C ≤ 14p²` at every
binary fork. A separate set statistic charges an excluded truth by one half
when the returned set is a singleton. Its transport and merge bounds yield
the sharper ordinary-accuracy estimate.

The Lean model uses finite real-weighted probability laws, actual stochastic
matrices, edge-state sampling, independent descendant sampling and the actual
Fitch merge. It does not assume the desired accuracy as a model field. The
tree type is finite but unbounded in size. The symmetric Poisson predicate
specifies every matrix entry, and its conversion to the edge bound is proved.
The classical identification of the Fitch root set with optimal parsimony
root states is cited background.

Binary branching and exact leaf observations are retained. Unary chains must
be composed into a single edge channel; a small bound on each link of a long
unary chain does not satisfy the theorem's tree hypothesis.

## Verification

**Source-reviewed, uncompiled Lean draft.** The package has **21 matching
Palomar target signatures**, independently copied definitions, and complete
proof source outside intentional Challenge placeholders. No kernel checking,
executed axiom audit, Comparator/NanoDa run, external submission or human peer
review is claimed.

Independent exact checks cover 87,380 set pairs, 486 conditional channel
models, 198,990 complete hidden-state histories, four polynomial identities
and 1,001 rational parameter values. They compare the direct hidden-state
law with the recursive Fitch law. These computations support the source
review; the uniform theorem is established by the mathematical induction.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
```

## Prior work and remaining question

The Fitch recursion and the earlier two-state short-edge results are credited.
Gascuel and Steel (2020) already proved high-birth Yule consistency for general
positive rate matrices. That result and their coupling idea are not claimed
here. The exact multistate critical ratio and limiting accuracy remain outside
this package.

**Priority is unconfirmed.** The publicly listed 2020 supplementary appendix
could not be retrieved during the source audit, so comparison against its full
proof remains necessary. The accessible article does not state the present
arbitrary-finite-tree bound; that absence does not establish novelty.
[Source review](docs/SOURCE_REVIEW.md) records the limitation and repository
exclusions. [Research log](docs/RESEARCH_LOG.md) records the selection, the
superseded weaker bound and what is not resolved here.

The user directed this research. OpenAI ChatGPT agents developed and reviewed
the mathematics, manuscript, source proofs and independent checks. The parent
repository's Apache-2.0 license applies.
