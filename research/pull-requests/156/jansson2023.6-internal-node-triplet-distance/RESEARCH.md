# Selection, sources and remaining work

## Selection

This batch first investigated older supertree problems. Existing work excluded
the triplet/quartet Pareto questions (`wilkinson2007.2`--`.7`), MinRS and MinIS
improvements, `steel2008.2`, `sdm.3`, and compatible-input `jansson2023.2`.
Rooted strict consensus, generic parent-set counting/consensus DAGs, and Gent's
ultrametric encoding had direct published follow-ups and were not repackaged.

The precise `jansson2023.6` target is a practical comparison algorithm, rather
than another optimization heuristic. It was screened against the repository
main branch, draft index and all PR descriptions through #104 before selection.
No previous package for this question was found. Other agents in this batch
work on distinct primary questions.

## Source audit (November 29, 2026)

1. Jansson, Mampentzidis, Sandhya (2023), Section 6, final triplet-distance
   question: explicitly requests O(q1 q2+n). The 2019 WABI predecessor asks the
   same question. Full author PDF read:
   https://www.df.lth.se/~jj/Publications/q-resolved_MAXRTC10_Inform_Comput_2023.pdf
2. Bansal, Dong, Fernandez-Baca (2011), *Comparing and aggregating partially
   resolved trees*, Section 7, Lemmas 7.1--7.10. These supply the LCA counting
   identities and the five-class/parametric decomposition. The draft explicitly
   credits them. Full author PDF read:
   https://compbio.engr.uconn.edu/wp-content/uploads/sites/2447/2018/05/BDF_PartiallyResolvedTrees_TCS.pdf
   Publisher DOI checked: https://doi.org/10.1016/j.tcs.2011.08.027
3. Brodal et al. (SODA 2013): O(n log n) general triplet distance, including
   parameterized distance, is existing work:
   https://doi.org/10.1137/1.9781611973105.130
4. Brodal--Mampentzidis (2021), cache-oblivious implementation and analysis:
   https://doi.org/10.1145/3433651 and author PDF
   https://cs.au.dk/~gerth/papers/jea21.pdf
5. Search phrases included the literal q1q2 bound, the paper title, and
   triplet distance/internal nodes with later years. An author dissertation and
   presentation also restate the question. No later solution appeared in this
   bounded search. Crawl dates are not treated as publication dates.

The priority claim is bounded: this work proposes the requested internal-node
bound, not a new triplet-distance definition, new LCA counting identities, or
the first subquadratic/general parametric algorithm. Publication priority
requires further expert review.

## Discovery record

An initial independent algorithm counted common fan triples as weighted
three-matchings in a child-intersection matrix. It passed exact tests.
Reading the 2011 formulas then gave a substantially shorter proof: singleton
terms vanish even in its mixed resolved/fan count. The simpler algorithm is the
main deliverable. The initial implementation remains an independent checker,
not a second novelty claim.

## Remaining work

- Lean elaboration, kernel replay, compiled axiom audit and Comparator/NanoDa.
- Human mathematical and literature review.
- Optimized array implementation and benchmarking against `qtd` and the
  cache-oblivious O(n log n) implementation. No empirical speed superiority is
  claimed from operation counts alone.
- The general O(n) rooted-triplet-distance question (`jansson2023.5`) remains
  open. This result becomes linear when q1 q2=O(n), not for arbitrary binary
  trees.
- Arbitrary independent triplet weights and quartet distance are not settled.
- External Palomar submission has not been performed.
