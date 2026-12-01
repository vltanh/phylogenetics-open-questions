# Literature and novelty audit

Audit date: 2026-11-29. Primary sources were inspected. This is a bounded search, not a certification that no previous proof exists.

| Source | Relevant established result | Relationship to this draft |
|---|---|---|
| Chifman–Kubatko (2014), [paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC4296144/), [DOI](https://doi.org/10.1093/bioinformatics/btu530) | SVDquartets estimates quartet trees from sites under the coalescent; asks how the quartet sampling budget should grow. | Original question. This draft answers a necessary exact-recovery coverage budget under a perfect oracle. |
| Arvanitakis–Chatziafratis–Luo–Makarychev (2026), [primary full text](https://arxiv.org/html/2604.17461v1), Appendix E | Linear uniform samples for approximate quartet-distance reconstruction; Appendix E gives an Ω(n³) nonadaptive exact-recovery query lower bound. The construction uses pendant four-leaf groups. | The explicit appendix was checked. Its lower bound does not establish the extra logarithmic factor for independent uniform sampling and fixed-target exact recovery. The present bound concerns this narrower sampling design and stronger budget requirement. |
| Steel–Sanderson (2010), [DOI](https://doi.org/10.1016/j.aml.2009.08.009) | Four-way partition characterization of collections determining all trees simultaneously. | Universal decisiveness differs from fixed-target recovery with probability over the samples. |
| Groot Koerkamp–Živný (2021), [author PDF](https://curiouscoding.nl/thesis/msc-thesis-paper.pdf), [DOI](https://doi.org/10.1016/j.tcs.2021.06.022), Theorem 7 | Random r-uniform hypergraph threshold `(r−1) log n/n` for absence of rainbow-free r-colourings. For r=4, in conjunction with four-way partitions, gives the order `n³ log n` for universal random decisiveness. | The asymptotic order is already known for the stronger simultaneous event. This draft does not claim the universal threshold as new. Its lower bound is a statistical minimax statement with the target fixed before sampling. |

Targeted searches included quartet exact-recovery sampling, pendant clusters, and coupon-collector terminology. No earlier identical fixed-target logarithmic lower bound was identified. The construction, decision averaging and second-moment method are elementary; novelty rests on the precise combination and quantifier order.

## A rejected parallel route

The catalogue's Wascher2021.5 asks about likelihood information in directly observed gene trees versus finite sequence samples. A generic Blackwell comparison needs the full genealogies, including branch times: conditional on topology alone, the sequence channel can still depend on the species parameter. A tempting three-taxon early-coalescence result is already explicit in Roch (2013), [primary proceedings PDF](https://psb.stanford.edu/psb-online/proceedings/psb13/roch.pdf), Sections 3.1–3.2: ML/GLASS/MT dominates any method there, with error `(2/3) exp(−tL)`. That route was rejected rather than packaged as an original advance.

## What remains open

The finite bound does not prove a matching exact-recovery algorithm in the original site-pattern model, control quartet estimation noise, identify an optimal finite leading constant, extend the Lean construction to `n` not divisible by three, or resolve composite-likelihood questions. The catalogue entry should remain unclaimed/open in its broad form unless the maintainer chooses a narrower status convention.
