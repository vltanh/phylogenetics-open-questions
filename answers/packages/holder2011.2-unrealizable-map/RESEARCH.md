# Research record: holder2011.2

## Selection and provenance

- Catalogue snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
- Row: `holder2011.2`, hub `gene-tree`, family `Maximum likelihood`, theoretical open problem from 2011.
- Primary source: [Holder–Steel, DOI:10.1016/j.jtbi.2011.04.005](https://doi.org/10.1016/j.jtbi.2011.04.005); [author-hosted full paper](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/Mark_Holder_Mike_Steel.pdf).
- Exact source location: Eq. (25), and the discussion in Section 2.3, p. 165.
- Research and source audit date: 29 November 2026.

The source combines edgewise Poisson count probabilities with pairwise endpoint probabilities conditional on additive path counts. It already notes that an impossible ancestral history can have positive score. The open question is whether such a history can be a maximum over counts and edge lengths. The present contribution proves a unique global maximum, rather than offering another positive-score obstruction.

Repository history and pull-request searches by the coordinating agent found no prior attempt at `holder2011.2` or the fallback `kiryu2011.3`. Targeted literature searches for the full source title together with MAP/maximizer, and for Holder–Steel with realizable/unrealizable/substitution-count terminology, found the original article and no subsequent resolution of this exact optimization question. This is a scoped search record, not a claim of exhaustive bibliographic novelty certification. The original authors have not been contacted.

## Routes considered and stopped

1. **Generic marginal-versus-joint MAP observations.** These explain why independent choices can conflict, but do not settle the authors' particular score. They were not retained as a result.
2. **Arbitrary-tree feasibility characterization or general hardness.** A direct approach would couple the sequences at internal vertices, and simple edgewise or pairwise compatibility is insufficient. No general tractability classification or hardness reduction was established. Pursuing it would delay the exact original counterexample, so it remains a separate open direction.
3. **Four-leaf star obstruction.** Four words with first two letters `AA, CC, GG, TT` give a convenient impossible all-one count vector. Three of these words already suffice; the three-taxon star also avoids unresolved multifurcation or topology comparisons and yields a sharper exact runner-up classification.
4. **Finite numerical count maximization.** Exploratory searches suggested the all-one optimum and feasible corners. This could not rule out arbitrarily large counts and was replaced by the uniform kernel bound.
5. **Operator/spectral tail bound.** A six-step symmetric-kernel estimate can establish a useful tail bound, but the exact runner-up needs the sharper four-step probability bound. The retained proof uses eight explicit radial shells and convex contraction, which also gives a direct, auditable Lean bridge from literal word walks.

## What was established

For every `n ≥ 4`, a specified three-taxon DNA alignment has a unique unrealizable global maximizing count vector. The proof optimizes all edge means, covers all nonnegative integer counts, identifies all second-highest and realizable maximizers, and gives an exact loss ratio. Every common exponential prior on expected total counts is covered as well as the original uniform prior. Padding constant sites makes the multiplicative gap arbitrarily large.

The independent computational checks use exact integer or rational arithmetic. They verify the polynomial certificates, literal full-word transition probabilities, candidate ranks and ancestral obstruction for finite diagnostic ranges. The theorems' unrestricted ranges come from the analytic proof and its Lean draft, not those ranges.

## What remains open

- A practical general algorithm for maximizing the source's score subject to a shared, realizable ancestral history on an arbitrary tree.
- A complexity classification for that constrained optimization and for history feasibility under succinct count/alignment input.
- A characterization of alignments or model classes for which all unrestricted composite maximizers are realizable.
- Extensions to unequal exponential prior rates, more general priors, unequal site rates and broader substitution models.
- The behavior under random-data sampling and any statistical consistency or inconsistency theorem.

The exact repair proved here is instance-specific: select any of the three explicitly realized corners. The work makes no general algorithmic claim.
