# A randomized numbering rule that uniformly improves two-locus STAR

For **four taxa and two independent, identically distributed MSC gene trees**, choose normalized STAR node numbers `(1, 1/4, 0)` with probability `1/3`, and `(1, 3/4, 0)` otherwise. Choose once for the whole data set, then run UPGMA, resolving each merge tie uniformly among its minimizing cluster pairs.

This rule has exactly the same probability of recovering the complete rooted species topology as standard STAR on every balanced species quartet, and a strictly larger probability on every caterpillar species quartet with positive finite internal branches. The result holds for every labeling. This is a partial answer to [question allman2013.1](https://doi.org/10.1089/cmb.2012.0101), Section 4, and advances its finite-sample optimization direction. The unrestricted question remains open.

An exact check of all 675 ordered input-pair and balanced-output combinations shows that the mixture also leaves the entire output shape distribution unchanged. It improves labeled topology accuracy in the experiment above. The four-way species-star shape imbalance discussed by Allman, Degnan and Rhodes remains unchanged under this rule. The companion PR proves the profilewise balanced-output identity and studies branch-specific optimal numberings. [Related PR #100](https://github.com/vltanh/phylogenetics-open-questions/pull/100)

The [seven-page paper](docs/paper.pdf) proves more: all normalized numberings have seven distinct input-output classes; all fixed class mixtures that uniformly dominate standard STAR form a four-vertex polytope; the proposed mixture is the unique best class distribution in that polytope. A [runnable exact prototype](checks/star.py), [independent computational checks](checks/verify.py), matching Lean proofs, and a Palomar submission package accompany it.

**Verification.** The pinned build passed. Sandboxed Comparator with the default Lean kernel accepted all twenty original targets. A dependency audit checked 441 local declarations for the permitted standard axioms. The exact Python/SymPy checks also passed. NanoDa reached the 12 GiB memory limit.

## Exact statement and scope

Let `X = exp(-x)` and `Y = exp(-y)` for the two internal species-tree branch lengths in coalescent units, so `0 < X,Y < 1`. For the caterpillar define

\[
A=\frac{X(1-X)Y(Y^3-3Y^2+3)}{81},\qquad
B=\frac{XY^2(1-Y)\{6-X(Y^3+Y^2-Y+3)\}}{54}.
\]

Both are strictly positive. The randomized rule's exact recovery gain over standard STAR is `A + 2B/3` for the caterpillar and zero for the balanced tree. For example, at `X = Y = 1/2`, caterpillar recovery improves from `27785/62208` to `3529/7776`, a gain of `149/20736` (about 0.00719).

The seven classes are:

| Class | Normalized middle number `a` | Representative |
|---|---|---|
| 0 | `0` | `0` |
| L | `0 < a < 1/2` | `1/4` |
| S | `a = 1/2` | `1/2` |
| M | `1/2 < a < 2/3` | `3/5` |
| T | `a = 2/3` | `2/3` |
| H | `2/3 < a < 1` | `3/4` |
| 1 | `a = 1` | `1` |

For nonnegative weights summing to one, uniform weak dominance over standard STAR is equivalent to

\[
w_0=w_1=0,\qquad 2w_L=w_M+w_T+w_H.
\]

Every such rule has zero balanced gain and caterpillar gain

\[
\tfrac32(w_M+w_T+w_H)A+(w_T/2+w_H)B.
\]

Its four vertices are standard STAR and the three mixtures placing probability `1/3` on L and `2/3` on M, T, or H. The L/H mixture is uniquely best among these uniform dominators, with uniqueness referring to class masses. This does not assert optimality among arbitrary tree estimators or among rules that sacrifice performance on some species trees.

There is one sampled lineage per taxon and one correctly observed rooted gene topology per locus. The numbering choice is independent of the data. The finite law is the explicit standard Kingman merger/event law; the Lean proofs use the finite merger-event law. More taxa, more loci, estimated gene trees, dependent loci, and data-adaptive numbering remain outside the proved result. The iid assumption matters: the checker records a negative gain for two independent loci with different branch parameters. See [research status](docs/research-status.md).

## What is new relative to the cited papers

[Allman, Degnan and Rhodes (2013)](https://doi.org/10.1089/cmb.2012.0101) already introduced generalized STAR, proved consistency, suggested exploring randomized numberings, and calculated two-locus star-tree balanced-output probabilities `19/81` and `21/81` for two choices. Those results are credited background.

[Degnan (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf) already derived moment and normal-approximation criteria for choosing numberings and distinguished those criteria from whole-tree success. The present result concerns **exact whole rooted-topology recovery**, simultaneously across every positive-branch quartet of both shapes, together with a complete class-mixture characterization. The audit did not locate this result in those sources or later primary-source search results; novelty still requires expert review.

[Degnan and Salter (2005)](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x) provides the standard coalescent background. The repository's earlier `than2013.4-normalized-mdc` draft informed the explicit finite merger-law presentation; the present package supplies its own definitions and imports none of that project.

## Reproduce the exact and source checks

From this directory, with Python 3.12:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python checks/verify_sources.py
python lean/scripts/sync_challenge_defs.py --check
python checks/star.py
python checks/build_submission.py
```

The exact checker compares recursive rooted-tree inference with an independently written bitmask-clade implementation, verifies affine comparison signs over the full parameter interval, checks relabeling, all 3150 target-table numerators and fourteen risk polynomials, and checks the displayed gain and cone identities. The [verification receipt](docs/verification.md) gives counts and boundaries. The source checker is static and does not replace elaboration or kernel verification.

## Lean and Palomar layout

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Matching manuscript source and rendered draft |
| `docs/lean-map.tsv` | Every numbered paper statement mapped to proof declarations |
| `lean/StarBias/Defs.lean` | Actual rooted trees, affine distances, two-stage UPGMA and finite MSC laws |
| `lean/StarBias/Finite.lean`, `Chambers.lean` | Finite certificates and full real-parameter class proof |
| `lean/StarBias/Tables.lean`, `Laws.lean` | Exact kernel table, exact risk identities and positivity |
| `lean/StarBias/Dominance.lean` | Full dominance polytope and unique optimal class distribution |
| `lean/StarBias/Relabeling.lean` | All 24 leaf permutations and transported probabilities |
| `lean/palomar/StarBias/Challenge.lean` | Mathlib-only challenge with canonical definitions copied verbatim |
| `lean/palomar/StarBias/Solution.lean` | Twenty corresponding proof wrappers |
| `lean/palomar/StarBias/comparator.json` | Comparator configuration with standard permitted axioms |
| `lean/palomar/StarBias/formalization.yaml` | Submission metadata and explicit review limitations |
| `lean/scripts/Audit.lean` | Axiom audit for the twenty original targets |
| `submission.zip`, `submission.zip.sha256` | Deterministic submission archive and checksum |
| `MANIFEST.sha256` | Hashes of archived source and paper files |

Lean and Mathlib are pinned to `v4.37.0-rc1`, with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and locked transitive dependencies. The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The dependency audit found only the permitted `propext`, `Classical.choice`, and `Quot.sound`.

Run `lake build` from `lean/`, then `lake env lean scripts/Audit.lean`. The Comparator configuration is `palomar/StarBias/comparator.json`.

Developed with OpenAI ChatGPT agents under The-Anh Vu-Le's research direction. License: Apache-2.0.
