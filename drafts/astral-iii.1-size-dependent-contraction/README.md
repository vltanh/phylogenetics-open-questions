# Split-size contraction can mislead species-tree inference

**Question:** `astral-iii.1`, from Zhang et al. (2018), asks when contracting gene-tree edges preserves ASTRAL's consistency.

**Draft result:** On six taxa, every unequal pair of edge-retention probabilities `p != q` for splits of sizes `2|4` and `3|3` admits a finite, strictly positive-branch MSC species tree for which a rival has greater expected **total quartet score**. The gap is greater than `|p-q|/2` for explicit parameters. Thus either proper nonempty deterministic split-size contraction policy can be positively misleading. This is a precise partial answer to the original question.

The contraction rule must be a Markov kernel of the observed unrooted gene topology, using randomness independent of the latent coalescent history. Conditional on each input topology, the edge marginals are `p` and `q`; correlations between edge decisions are unrestricted. The result does **not** assert failure of actual bootstrap thresholds, and does not settle equal nontrivial randomized marginals or every ASTRAL-III candidate-space heuristic.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Definitions](lean/SizeContraction/Defs.lean) and [proofs](lean/SizeContraction/Main.lean).
- [Independent Challenge](lean/palomar/SizeContraction/Challenge.lean), [Solution](lean/palomar/SizeContraction/Solution.lean), [metadata](lean/palomar/SizeContraction/formalization.yaml), and [Comparator configuration](lean/palomar/SizeContraction/comparator.json).
- [Exact MSC checker](checks/verify.py), [verification results](checks/verification.json), and [source/attempt record](docs/SOURCES_AND_ATTEMPTS.md).
- [Review scope](docs/REVIEW.md) and reproducible [submission builder](checks/package.py).

## Why the obstruction works

Two protected cherries reduce the coalescent to four ancestral lineages. The true and rival species trees differ on four quartet calls. On those quartets the matching gene topology has one central edge of one size, while the rival topology has a central edge of the other size. Unequal retention can reverse their score comparison when the species internode is sufficiently short. The proof derives the probabilities by enumerating actual Kingman merger histories and bounds the exceptional event where a protected cherry fails to coalesce. All branch lengths are finite and positive.

For the two deterministic policies, the especially simple choices `t = r = log(2)` and `L = log(1000)` give a proved expected improvement exceeding `0.3`. Independent complete finite-branch MSC enumeration gives:

| Retained edge size | Exact rival-minus-true score gain | Rooted gene trees evaluated |
| --- | ---: | ---: |
| `3|3` only | `29737631 / 90000000` (about `0.330418`) | 945 |
| `2|4` only | `10573353 / 32000000` (about `0.330417`) | 945 |

These exact computations validate the biological model embedding independently of the conservative proof bound.

## Formal status

The pinned Lean build and axiom audit passed for all 22 targets. The shipped Comparator accepted the Solution in both NanoDa and the default Lean kernel. The Challenge contains the intentional proof placeholders.

The formalized finite model includes literal six-label genealogies, unrooted split extraction, all 15 quartet sets, every retention subset, explicit Kingman pair mergers, independent two-lineage branch survival events, arbitrary normalized exceptional-event laws, positive branch realization by logarithms, and the strict score inequalities. Standard MSC waiting-time laws and the strong-law inference consequence are cited mathematical background; no continuous-time probability space is constructed.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/independent_audit.py
python3 lean/scripts/sync.py --check
cd lean
lake exe cache get
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/SizeContraction/comparator.json
cd ../docs
pdflatex -output-format=pdf -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -output-format=pdf -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python3 checks/package.py
```

Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator finds the bundled NanoDa executable through the toolchain bin directory added above.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex developed the construction, proof draft, manuscript, and checks. A separate agent independently derived both score constructions and audited the finite MSC calculation. No human review or exhaustive novelty certification is claimed. License: Apache-2.0.
