# Tree selection and exchange scoring

## Primary literature and consequences

| Source inspected | Finding relevant to this package | Consequence |
|---|---|---|
| Matsen, Gallagher, McCoy (2013), [paper](https://doi.org/10.1093/sysbio/syt044), [author PDF](https://matsen.fhcrc.org/papers/matsen2013minimizing.pdf) | Discussion asks for smarter exchanges/reassignment and more use of optimality intervals. The Methods already give continuous-mass handling through a quadratic bubble/Voronoi refinement. | Target the complete swap computation. Do not claim the refinement or finite exact global optimization as new. |
| Tamir (1996), [tree p-median](https://doi.org/10.1016/0167-6377(96)00021-1) | Polynomial exact tree-median optimization in `O(pn²)`. | The broad tractability question has a prior answer. |
| Markin et al. (2023), [PARNAS](https://doi.org/10.1093/sysbio/syad028), [official implementation](https://github.com/flu-crew/parnas) | Exact weighted phylogenetic representative selection, with practical objectives and reference-count/coverage functionality. | This is a stronger global optimization baseline, no end-to-end advantage over it is established here. |
| Resende and Werneck (2007), [published paper](https://doi.org/10.1007/s10479-006-0154-0), [author manuscript](https://optimization-online.org/wp-content/uploads/2003/09/717.pdf) | Equations for insertion gain, removal loss, and the interaction correction already yield a customer-candidate scan, Whitaker's fast interchange is credited there. | The hinge exchange identity is standard algebra, not the novelty claim. Incremental updates also have substantial prior work. |
| Schubert and Rousseeuw (2021), [FastPAM paper](https://arxiv.org/abs/2008.05171) | Reuses nearest/second-nearest information and removes the naive removal factor from generic PAM evaluation. | Compare with `O(MF)`, not a naive `O(kMF)` baseline. |
| Lyu, Gagie, He, Nekrich, Zeh (2023), [SOLE author PDF](https://web.cs.dal.ca/~mhe/publications/cocoon23_localeffects.pdf) | Tree separator structures aggregate local effects efficiently, centroid decomposition is an established device. | Credit the geometric data-structure ingredient. The current focus is colored signed thresholds and shared offline query orders. |
| Oudjit and Stallmann (2021, first online 2020), [2-medians of a tree](https://doi.org/10.1002/net.21978) | Reviews and improves special-purpose exact small-`p` algorithms, including known `O(n log n)` two-median algorithms. | This package is not a claim to the fastest global tree-median solver, even for small `k`. Only the publisher's abstract/reference list was inspected for this supplementary comparison. |

This accelerates evaluation of a fixed selection’s exchanges. Global optimality and machine runtime are separate questions.
