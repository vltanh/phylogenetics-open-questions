# Sharp seed bounds and sparse kernels for B-quartet inference

**Verification, 29 November 2026.** The pinned Lean build, axiom audit and sandboxed Comparator passed. The draft notes below record the original review.

**Question:** `allman2023.5`. **Scope:** partial advance in computational control
and error amplification. The published TINNiK algorithm already supplies the
question's stated `O(n^5)` baseline; this package credits it.

For any quartet table, including incompatible empirical data, `s` initial
B-quartets produce at most `C(s+3,4)` B-quartets after closure. This bound is
sharp for every positive `s`. Complete collapse on `n` taxa requires at least
`n−3` total seeds, and exactly `n−3` false B labels suffice on an otherwise
correct binary-caterpillar quartet table.

The closure never leaves the initial seeds' taxon support, which has at most
`4s` taxa. The included sparse worklist therefore needs at most
`16s C(s+3,4)` replacement-neighbour scans, or `O(s^5)` with random-access
quartet labels. Reading a dense table still costs `O(n^4)`; the general
worst-case closure bound remains `O(n^5)`.

**Here `s` counts all initial B-quartets.** The false-seed interpretation is for
binary-tree truth, whose true B set is empty. For networks with correct initial
B-quartets, a single erroneous label can already cause major propagation;
a uniform theorem shows that one false `2+2` label saturates the true B set
of a tree of blobs with two internal vertices. If the two leaf groups have
sizes `l,r≥2`, the total false output is `C(l,2) C(r,2)`, including the seed.

## Deliverables

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Lean proof library](lean/BlobAmplification/Main.lean), with concrete finite
  definitions of the actual inference rule and its least closure.
- [Palomar Challenge](lean/palomar/BlobAmplification/Challenge.lean),
  [Solution](lean/palomar/BlobAmplification/Solution.lean),
  [configuration](lean/palomar/BlobAmplification/comparator.json), and
  [metadata](lean/palomar/BlobAmplification/formalization.yaml).
- [Exact closure implementation](checks/closure.py),
  [independent checks](checks/verify.py), and [results](checks/results.json).

## Verification status

The mathematical proof and Lean source were reviewed. **Lean compilation,
kernel verification, Comparator, and NanoDa were not run**, as requested for
this draft. The proof libraries and Solution have no proof admissions. The
independent Challenge contains eight intentional placeholders. A submission
bundle is prepared; formal acceptance and external registration remain pending.

Exact Python checks passed:

| Check | Cases |
| --- | ---: |
| Every five-taxon table with B or one of three resolved labels | 1,024 |
| Every seed family on a six-taxon caterpillar | 32,768 |
| Arbitrary tables on seven to nine taxa | 360 |
| Sharp fan constructions, `n=4,…,16` | 13 |
| One-false-seed constructions, all `l,r=2,…,6` | 25 |

The two independent closure algorithms agree. The minimum complete-collapse
seed count on six taxa is three. The fan examples finish within three
synchronous rounds.

## Proof and formal coverage

The upper bound comes from a finite envelope: merge seed supports whenever
they overlap in at least three taxa. A block formed from weight `w` contains at
most `w+3` taxa. At termination, different blocks overlap in at most two taxa;
the two B-premises of any rule must therefore lie in a single block. The union
of all block quartets contains the actual closure. Superadditivity of
`C(w+3,4)` gives the bound.

The sharp construction seeds `{0,1,n−1,x}` for each other taxon. The correct
caterpillar resolutions separate any two such additional taxa in a quartet
with the endpoints, triggering the full closure.

| Result | Main Lean declaration |
| --- | --- |
| Arbitrary-table output bound | `closure_card_bound` |
| Universal total-seed lower bound | `complete_collapse_requires_seeds` |
| Exact minimum on the correct caterpillar table | `caterpillar_minimum` |
| Attainment for every positive seed count | `output_bound_attained` |
| No taxa outside initial support | `support_locality` |
| At most `4s` active taxa | `activeTaxa_card_bound` |
| Sparse worklist scan bound | `sparse_scan_bound` |
| Uniform one-false-seed collapse on two-polytomy truth | `one_false_seed_collapse` |

The ordered quartet table is the concrete encoding of a binary caterpillar.
Graph extraction is not separately formalized. The scan theorem bounds the
cost of a non-repeating set of processed closure quartets; correspondence of
the Python queue to that set is a paper argument and an independent check.
The three-round observation is not a separate Lean execution-trace theorem.
One-error saturation has a uniform Lean draft; its elementary `2+2` counting
corollary is stated and proved in the paper. These boundaries are also recorded in the paper and
submission metadata.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/closure.py checks/example.json
python3 lean/scripts/audit_sources.py
```

When kernel verification is requested:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BlobAmplification/comparator.json
```

Build the manuscript with `latexmk -pdf paper.tex` from `docs/`.
The Palomar project path is `allman2023.5-b-quartet-amplification/lean`.
See [SUBMISSION.md](SUBMISSION.md) for the pending verification checklist.

## Literature and remaining work

The B-rule is from Allman et al. (2023),
[Theorem 2](https://doi.org/10.1007/s00285-022-01838-9).
Allman et al. (2024),
[TINNiK](https://doi.org/10.1186/s13015-024-00266-2), already proves and implements
the arbitrary-table `O(n^5)` worklist baseline. The bounded literature search
found no B-rule-specific sharp seed-count or sparse-support statement; this is
not an exhaustive novelty certification. A proposed stronger multipartition
characterization of closed B components remains unproved and is not used.

General `O(n^4)` closure, optimality of the sparse running-time dependence,
probabilistic noise amplification, and end-to-end gene-tree estimation error
remain open here. This package supplies no network-identifiability or
statistical-consistency theorem.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument,
Lean draft, manuscript and checks. No human mathematical review is claimed.
Apache-2.0, under the repository [LICENSE](../../docs/LICENSE).
