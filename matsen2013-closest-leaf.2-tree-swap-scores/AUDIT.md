# Repository and literature audit

Audit date: 29–30 November 2026. Question:
`matsen2013-closest-leaf.2`, General placement, theoretical further work (2013).
Starting repository commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository exclusion check

The collective audit searched the working tree, all fetched history and refs,
historical paths, and open/closed/merged pull requests. Exact-ID PR searches
found no `.2` research package. Reproducible local checks included:

```sh
git log --all --format='%H %s' -- '*matsen2013-closest-leaf.2*'
git log --all -G 'matsen2013-closest-leaf[.]2' --format='%H %s' -- '*.md' '*.tex' '*.lean' '*.py'
git show 55c559db:PLACEMENT.md
```

The exact-path history was empty. The content search found commit
`55c559dbb81eaae36b92a8536ec18229e742c800`, whose screening table said that
PARNAS already supplies a practical exact algorithm and deferred further work
until a specific improvement and computational model were supplied. That was a
screening-only deferral: there was no proof, implementation, or package for `.2`.
This package is eligible under that distinction; it does not claim the ID had
never been mentioned.

The neighboring `.1` is already marked solved in `questions.tsv`, with Tamir and
PARNAS cited. Prior packages/PRs for `.3` (including PRs
[7](https://github.com/vltanh/phylogenetics-open-questions/pull/7) and
[71](https://github.com/vltanh/phylogenetics-open-questions/pull/71)) address local
traps and were excluded as research targets. No claim from those packages is
repackaged here. General placement IDs `pplacer.1` and `misa.7` were also excluded
by the shared repository audit.

## Primary literature and consequences

| Source inspected | Finding relevant to this package | Consequence |
| --- | --- | --- |
| Matsen, Gallagher, McCoy (2013), [paper](https://doi.org/10.1093/sysbio/syt044), [author PDF](https://matsen.fhcrc.org/papers/matsen2013minimizing.pdf) | Discussion asks for smarter exchanges/reassignment and more use of optimality intervals. The Methods already give continuous-mass handling through a quadratic bubble/Voronoi refinement. | Target the complete swap computation. Do not claim the refinement or finite exact global optimization as new. |
| Tamir (1996), [tree p-median](https://doi.org/10.1016/0167-6377(96)00021-1) | Polynomial exact tree-median optimization in `O(pn²)`. | The broad tractability question has a prior answer. |
| Markin et al. (2023), [PARNAS](https://doi.org/10.1093/sysbio/syad028), [official implementation](https://github.com/flu-crew/parnas) | Exact weighted phylogenetic representative selection, with practical objectives and reference-count/coverage functionality. | This is a stronger global optimization baseline; no end-to-end advantage over it is established here. |
| Resende and Werneck (2007), [published paper](https://doi.org/10.1007/s10479-006-0154-0), [author manuscript](https://optimization-online.org/wp-content/uploads/2003/09/717.pdf) | Equations for insertion gain, removal loss, and the interaction correction already yield a customer-candidate scan; Whitaker's fast interchange is credited there. | The hinge exchange identity is standard algebra, not the novelty claim. Incremental updates also have substantial prior work. |
| Schubert and Rousseeuw (2021), [FastPAM paper](https://arxiv.org/abs/2008.05171) | Reuses nearest/second-nearest information and removes the naive removal factor from generic PAM evaluation. | Compare with `O(MF)`, not a naive `O(kMF)` baseline. |
| Lyu, Gagie, He, Nekrich, Zeh (2023), [SOLE author PDF](https://web.cs.dal.ca/~mhe/publications/cocoon23_localeffects.pdf) | Tree separator structures aggregate local effects efficiently; centroid decomposition is an established device. | Credit the geometric data-structure ingredient. The current focus is colored signed thresholds and shared offline query orders. |
| Oudjit and Stallmann (2021; first online 2020), [2-medians of a tree](https://doi.org/10.1002/net.21978) | Reviews and improves special-purpose exact small-`p` algorithms, including known `O(n log n)` two-median algorithms. | This package is not a claim to the fastest global tree-median solver, even for small `k`. Only the publisher's abstract/reference list was inspected for this supplementary comparison. |

Searches covered exact question/title strings, ADCL and PARNAS follow-ups,
tree-metric PAM/k-medoids, fast interchange, tree swap evaluation, centroid cone
sums, and local-effect data structures. Additional targeted queries included:

```text
"p-median" "tree" "swap" "centroid"
"k-medoids" "tree metric" swap algorithm
```

Tree *space* clustering using Robinson–Foulds distances was distinguished from
facilities on one fixed weighted tree; the former is not the current model.
Negative search results do not prove priority. The inspected primary sources
did not give the explicit complete colored batch evaluator with the operation
count stated here. A specialist may know an earlier equivalent construction.

## Choices made after the audit

The initial generic cone formula would have reproduced established fast
interchange. The useful remaining step was to batch all insertion queries over
a centroid hierarchy, then reuse their sorted orders for each removal color.
Total source incidences are `O(M log N)` across all colors, while query visits
are `O(kF log N)`. This is the specific tree-geometry improvement studied here.

Continuous mass and unrestricted global exact optimization were set aside
because their straightforward formulations already have prior answers. A
claimed new practical speedup was also set aside: the present prototype has
correctness checks, not a comparative performance study. The package is marked
**Partial**, with its uncompleted directions recorded in `STATUS.md`.
