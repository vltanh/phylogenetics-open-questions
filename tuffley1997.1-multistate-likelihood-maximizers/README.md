# All multistate likelihood maximizers from two deletion forests

**Question:** `tuffley1997.1`, Tuffley and Steel (1997), Section 7, p. 606.

**Result:** a complete characterization of all optimizing edge parameters
for one character in the independent symmetric random-cluster representation, for
every number of states `r ≥ 2`. It includes continuous families and all boundaries.

**Verified:** the complete Lean build and the axiom audit passed for all **61
library/Solution declarations**. Comparator matched all four standalone submission
statements and both **NanoDa and Lean's default kernel accepted the solution**.
The independent exact checks also passed. See the [verification receipt](docs/verification.md)
and [successful CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270754720/job/141370895002).
The package is prepared for Palomar submission; independent novelty review remains open.

## Exact statement and formal boundary

Let `G` be a finite simple graph, `L` its observed vertices, and `χ` their states.
After deleting an edge set `D`, let `c(D)` count the components meeting `L`. Call
`D` compatible when every component has observations of at most one state, and let
`k` be the minimum of `c(D)` over compatible cuts. These are actual graph components
and an actual minimum over edge subsets, not axiomatized costs.

Independently cut edge `e` with probability `q(e)`, then colour the components
independently and uniformly from the `r` available states. The likelihood is the
explicit finite sum of the resulting observation probability over all cut sets.
For `q ∈ [0,1]^E`, put `H={e:q(e)=1}` and `U={e:q(e)>0}`. The proved criterion is

\[
 q\text{ globally maximizes likelihood}
 \iff H\text{ compatible and }c(H)=c(U)=k.
\]

The maximum is `r^(-k)` and is attained. The criterion allows unused states,
arbitrary observed vertices, missing observations, unobserved components,
degree-two vertices, and multifurcations. On general finite graphs it concerns
exactly the stated cluster-colouring law.

On trees this law is the standard random-cluster representation of the symmetric
Markov model, with conventional off-diagonal parameter `p(e)=q(e)/r`. The local
kernel identity is included in the Lean source. The global representation theorem
is cited from Casanellas and Steel (2017), Proposition 2, rather than formalized
anew. It is not a Lean axiom. Likewise, `k=s+1` for a nonempty tree character is
interpreted through the published Tuffley–Steel maximum-value theorem. All new
numbered manuscript claims concern exactly the explicit cluster law.

## Layout

| Path | Contents |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Full draft and sources |
| `docs/theorem-map.md` | Every numbered result mapped to Lean |
| `docs/verification.md` | CI evidence, kernel results and source hashes |
| `lean/MultistateLikelihood/Forest.lean` | Graph deletions, component probability, monotonicity, combinatorial minimum |
| `lean/MultistateLikelihood/Mixture.lean` | Bernoulli support and equality in a mixture bound |
| `lean/MultistateLikelihood/Main.lean` | Maximum, attainment, interval property, full criterion |
| `lean/palomar/MultistateLikelihood/` | Standalone Challenge, matching Solution, metadata and Comparator config |
| `lean/scripts/sync_challenge.py` | Copies exact definitions and target signatures; `--check` detects drift |
| `lean/scripts/Audit.lean` | Checks every library/Solution declaration for nonstandard axioms |
| `checks/verify.py` | Independent exact-rational comparison with ordinary tree pruning |

The Challenge intentionally contains four target `sorry` placeholders. The
library and Solution contain none. The full axiom audit allows only `propext`,
`Quot.sound`, and `Classical.choice`; no new axioms are assumed.

## Reproduce

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest fixes dependency commits.
From `lean/`:

```sh
lake exe cache get
lake build
python3 scripts/sync_challenge.py --check
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MultistateLikelihood/comparator.json
```

The comparator sandbox requires bubblewrap. From this directory:

```sh
python3 checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The exact Python checks passed on **2,973 instances and 21 points of a continuum
family**. They compare ordinary Markov pruning, the cluster expansion, and the
optimizer criterion, with two through five states and arbitrary observed sets.
They support the model correspondence independently of the formal proof.

## Scope, novelty and remaining work

Once `k` is supplied, checking the criterion requires two graph traversals. The
draft does not claim a new maximum-parsimony tree algorithm, measured performance
improvements, or better statistical reconstruction. Shared branch parameters
across sites, clock constraints, and unequal stationary frequencies remain outside
its scope. Kernel verification and submission-package checks are complete.
Independent specialist review of interpretation and novelty remains outstanding.

The original question's wording and location were read from the catalogue because
the original full text was inaccessible. Accessible primary follow-up sources
confirm the model and known maximum. No earlier statement of the two-forest
criterion was located; this search does not establish novelty.

## Sources

- Tuffley and Steel (1997), *Links between maximum likelihood and maximum parsimony
  under a simple model of site substitution*, BMB 59:581–607.
  [DOI](https://doi.org/10.1007/BF02459467).
- Casanellas and Steel (2017), *Phylogenetic mixtures and linear invariants for
  equal input models*, JMB 74:1107–1138.
  [DOI](https://doi.org/10.1007/s00285-016-1055-8),
  [primary text](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf).
  Section 2.3 and Proposition 2 establish the cluster representation.
- Fischer and Thatte (2010), *Revisiting an equivalence between maximum parsimony
  and maximum likelihood methods in phylogenetics*, BMB 72:208–220.
  [DOI](https://doi.org/10.1007/s11538-009-9446-2),
  [arXiv](https://arxiv.org/abs/0808.3609). Theorem 3.1 recalls the known maximum.
- Chor, Hendy, Holland and Penny (2000), *Multiple maxima of likelihood in
  phylogenetic trees: an analytic approach*, MBE 17:1529–1541.
  [DOI](https://doi.org/10.1093/oxfordjournals.molbev.a026252).
  This related work concerns shared-parameter, multisite likelihood.

OpenAI Codex generated the candidate proof, source, computations and manuscript
under the maintainer's direction. No human specialist has reviewed the manuscript
line by line, and no external submission has been made.
