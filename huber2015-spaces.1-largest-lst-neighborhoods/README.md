# The largest LST neighborhoods in level-one network space

**Question:** `huber2015-spaces.1`, posed in Remark 1 of Huber, Linz, Moulton and Wu,
[*Spaces of phylogenetic networks from generalized nearest-neighbor interchange
operations*](https://doi.org/10.1007/s00285-015-0899-7), published online in 2015 and
in *Journal of Mathematical Biology* 72 (2016), 699–725.

## Result

For every `n ≥ 4`, the largest local-subnetwork-transfer neighborhood of an
unrooted binary level-one network on `n` taxa has

\[
4n-10-\left\lfloor\frac{n+1}{7}\right\rfloor
\]

neighbors. A network attains the maximum exactly when:

1. Every cycle has length four or five.
2. No edge joins two cycles.
3. Exactly `floor((n+1)/7)` internal vertices lie outside cycles.

The construction covers every `n ≥ 4`: seven explicit seeds on 4–10 taxa,
followed by a repeatable operation adding seven taxa, one ordinary internal
vertex and two pentagons. On three taxa, the tripod and triangle both have one
neighbor.

**Verification boundary.** Lean proves the full optimization and construction
on an actual inductive block-tree encoding. It derives the structural identities
from the encoding; none is assumed in the main theorem. The optimized score is
the explicit expression from the original paper's Theorem 3. That published
identification with the number of distinct LST neighbors, and the graph-to-block
correspondence, are described and cited in the draft but are not re-formalized.
This is therefore a complete new proof of the count optimization, rather than a
Lean implementation of the underlying graph edit operations.

## Stronger conclusions

Let `t` count ordinary internal vertices, `b3` triangles, `b4` squares, `l`
cycle-to-cycle links, and `E = Σ(k−5) b_k` over cycle lengths `k ≥ 6`. The proof
derives nonnegative `w` and the exact identities

\[
\delta=t+b_3+2E+2l,\qquad \sigma+\delta=4n-10,
\]

\[
7\delta+5=n+3w+b_4+9b_3+13E+11l.
\]

Consequently a network whose score is at most `g` below the maximum satisfies
`3w+b4+9b3+13E+11l ≤ 7g+6`. Every maximizer satisfies
`3w+b4+((n+1) mod 7)=6`, so it has at most six squares and at most two edges
counted by `w`. These are proved for arbitrary network size.

## Paper and proof

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Definitions](lean/LSTMax/Defs.lean): full block/forest grammar and score.
- [Structural induction](lean/LSTMax/Structure.lean): degree and incidence
  identities; exact meaning of the cycle-length condition.
- [Sharp bound and equality](lean/LSTMax/Bounds.lean): maximum bound,
  characterization, stability and residue refinement.
- [All-order construction](lean/LSTMax/Attainment.lean): explicit witness and
  `maximum_and_characterization`.
- [Three-taxon boundary](lean/LSTMax/Small.lean).

All numbered new assertions in the paper have corresponding Lean declarations;
the paper gives the complete mapping. The proof project uses Lean 4.37.0-rc1 and
`Std`, with no Mathlib dependency.

## Verification

From this directory:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge.py --check
cd ..
python checks/verify.py --max-taxa 100
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The axiom audit fails on any theorem depending on an axiom outside
`propext`, `Quot.sound`, and `Classical.choice`. Proof-bearing files have no
`sorry`, custom axioms, or compiler-trusted computations. The independent Python
dynamic program minimizes the deficit over the complete block grammar, for every
taxon count up to the requested bound. It confirms the formula for 3–100 taxa;
the Lean theorem proves all orders.

## Palomar package

The [submission directory](lean/palomar/LSTMax/) contains:

- `Challenge.lean`: independent definitions and seven statements, with the
  intentional challenge proof holes.
- `Solution.lean`: the same statements with checked proofs.
- `comparator.json`: comparator entry points and standard-axiom allowlist.
- `formalization.yaml`: provenance, mathematical scope and paper alignment.

`scripts/sync_challenge.py --check` checks literal equality of copied definitions
and theorem statements against the proved library. The challenge's intentional
holes are excluded from the proof audit. This is a locally checked submission
package; no Palomar upload or successful comparator execution is claimed.
The local comparator attempt was blocked by the container's bubblewrap sandbox
(`NETLINK_ROUTE socket: Operation not permitted`). Independent CI passed the
build, strict axiom audit and literal statement-alignment check; see
[`checks/verification.txt`](checks/verification.txt).

## Status and remaining work

The all-order score maximum, every equality case, explicit realization, stability
and three-taxon boundary are proved. The graph-level consequence uses the original
published neighborhood formula. A future graph formalization could verify that
formula and the block correspondence as well; neither is concealed as a new axiom
or an assumption of the proved block-tree theorem.

The proof and manuscript were prepared by OpenAI Codex under the maintainer's
direction. No human review or source-author endorsement is claimed. A literature
check located the original open question and related work on other network move
sets; it did not locate a published solution of this exact maximization problem.
