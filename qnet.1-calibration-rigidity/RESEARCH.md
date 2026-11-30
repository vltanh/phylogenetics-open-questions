# Research record

**Catalogue question:** `qnet.1`, network / Quartet and quintet inference, 2007.
**Full-question status:** Partial. **Specific classification:** Claimed.
Audit date: November 29, 2026.

## Repository audit and nonduplication

Baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
The clone exposed 308 remote refs. The audit searched:

- Every remote root tree for `qnet.*` directories: none found.
- Main-branch Markdown/TSV content for `qnet.1`, `qnet.2`, `QNet` and `QNET`.
- All-ref commit subjects for `qnet`.
- GitHub PRs in all states for `"qnet.1" OR "qnet.2"`, and the broader
  QNet/quartet keyword families.
- A coordinating-agent all-ref text audit, not only directory and title matches.

The last audit found a **prior literature screen**, at
`origin/research/kolbow2026-shared-quartet-dp-20261129`,
`kolbow2026.1-shared-quartet-dp/RESEARCH.md`, Selection. It says that expected
internal-length, site-pattern, geometric and squangle approaches exist; that no
new substantial weighting theorem was established there; and that SuperQ
already represents the supernetwork direction. This is disclosed explicitly:
the questions were previously mentioned and screened. No existing qnet.1
package or original attempt/result on coordinate-calibration rigidity was
found. We do not claim that the question had never appeared in repository text.

PR #102, `huber2018.1-dense-qnet-recognition`, concerns recognition of unweighted
level-1 **quarnets**, not QNet weight calibrations. Its use of the word “qnet”
does not make it this result. No earlier package is modified here.

## Primary literature and what it establishes

1. Grünewald, Forslund, Dress and Moulton (2007),
   [QNet](https://doi.org/10.1093/molbev/msl180), especially the definitions,
   least-squares discussion and concluding weighting request. The input weights
   sum split weights; this work does not replace that definition.
2. Grünewald, Moulton and Spillner (2009),
   [Consistency of QNet](https://doi.org/10.1016/j.dam.2008.06.038), especially
   Section 6.2. Private quartet rows, full column rank and exact consistency are
   known results. Their interval proof is included here to close the formal
   bridge; it is not claimed new.
3. Grünewald et al. (2013),
   [SuperQ](https://doi.org/10.1109/TCBB.2013.8), with its
   [primary publication record](https://pubmed.ncbi.nlm.nih.gov/23702551/) and
   [author-institution record](https://ueaeprints.uea.ac.uk/id/eprint/47444/).
   The abstract explicitly describes breaking partial input trees into quartets
   and adapting QNet to combine them. This answers **qnet.2**. Its 2008
   predecessor is recorded at
   [the authors' institute](https://edoc.mdc-berlin.de/id/eprint/17344/).
4. Yang, Grünewald and Wan (2013),
   [Quartet-Net](https://pmc.ncbi.nlm.nih.gov/articles/PMC3670728/), describing
   parsimony-based quartet/triplet weights, comparing expected-branch-length
   weights, and extending split-system consistency. These are prior weighting
   and reconstruction methods, not this coordinate-preserver classification.

Search queries included:

```
QNet supertree supernetwork weighted quartets Grunewald 2007 subsequent supernetworks
"QNet" "quartet weights" supernetwork consistency
QNet quartet weights consistency missing taxa weights sampling bias SuperQ mathematical weights
quartet weight function circular split reconstruction inversion local quartet weights
"quartet" "coordinatewise" circular weights
"split" "cone" "diagonal" quartet weights
"QNet" "weight" "normalization" consistency
"circular" "quartet weights" transformation
```

Both web search systems were used, with the original QNet and follow-up primary
papers inspected. No source located states the full arbitrary zero-fixing
coordinatewise classification. This is a bounded priority audit, not proof
that no such result exists anywhere.

## Why this route was chosen

The original request is long-standing and broad. Repackaging the known SuperQ
construction or a generic inverse-probability weighting identity would not
advance it. The selected question instead has a complete uniform answer:
which independent transformations preserve the exact circular signal model?
The result applies to arbitrary real weights, arbitrary supported split sets,
and every number of taxa at least five. It requires no regularity assumptions.

The actual mathematical work is the private-row coefficient identity, the
uniform overlap construction, propagation of arbitrary calibration functions,
and the resulting Cauchy rigidity. The practical conclusion distinguishes data
value scaling from residual weighting; the latter theorem is intentionally
presented as an elementary safe alternative, not as new least-squares theory.

## Established and outstanding

Established in the paper with matching source-level Lean proofs:

- Exact fixed-order independent-calibration classification for all `n ≥ 5`.
- Sharp four-taxon exception.
- Complete multiplicative-confidence-factor specialization.
- Explicit square and saturation obstructions at every `n ≥ 5`.
- Confidence-weighted exact recovery under positivity only on private rows.
- Explicit literal-taxonomy witnesses; no assumed main combinatorial result.

Independent exact checks and static interfaces pass. Lean compilation and
kernel/comparator verification are pending, as are human mathematical review
and specialist priority review. The broad qnet.1 request remains Partial:
source-data weighting, finite-sample risk, missing data and order selection are
not settled. No claim is made for transformations depending jointly on several
coordinates or for output in an unrestricted union of circular-order cones.

No authors were contacted, and no external Palomar submission was made.

## Continuation checkpoint: November 29, 2026

The continuation audit checked 402 remote references and looked specifically
for a practical noisy-data extension. Queries included `QNet quartet "safety
radius" robustness`, `QNet "error" "consistency" circular quartet weights
robustness`, and `"QNet" "radius" quartet robustness consistency`. The
classification alone does not produce a sequence-to-quartet-weight estimator.
Generic least-squares projection bounds, private-row inversion bounds and
reweighting the residual are established linear-algebra tools; packaging those
as a new weighting method would overstate this result. A substantive next step
needs a specified sequence observation model and a weight estimator with a
uniform statistical or reconstruction guarantee, including order selection
where applicable. No such extension is claimed here, so the paper and its
formal targets are unchanged and the full question remains Partial.

Two alternative questions were screened and excluded. `nanuq.1` is explicitly
answered by [NANUQ+ (2025)](https://doi.org/10.1186/s13015-025-00274-w), already
recorded in PR #49. Deep cross-question text search also found a previous
original attempt on `banos2019.2`: bounded-obstruction editing was tried and
parked in `nanuq-plus.3-sharp-error-regions/RESEARCH_NOTES.md` and
`yang2014-quartetbased.3-rate-uniform-threshold/RESEARCH_SELECTION.md` on the
corresponding November 29 research branches. The missing bridge was a complete
bounded local characterization for the observable quartet types in Baños's
model. That question is therefore not an untouched alternative, even though
it has no directory named after its own catalogue ID.
