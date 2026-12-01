## Partial — connected maximum-likelihood regions (`yang2000.2`)

Yang's 2000 question asks whether each topology occupies a contiguous part of the sample space in more general phylogenetic maximum-likelihood problems. This PR closes a precise, general attained-fit formulation and states the additional hypotheses needed for strict winners and topology labels. The catalogue question remains **Partial**.

### Results

- For any model in a finite multinomial simplex, the data having an attained finite global maximum-likelihood fit in a path-connected distribution stratum form a path-connected region.
- If `q` fits `p`, it remains optimal along `(1-t)p+tq` and is the unique maximizing distribution for every `t>0`, including boundary and zero-frequency cases.
- The conclusion survives arbitrary tie-breaking between maximizing distributions with fixed distribution labels. Strict-winning regions require a path-connected exclusive core, explicitly disjoint from the competing models.
- The optimizer incidence space strongly deformation retracts onto its diagonal stratum. An approximate-fit version gives a quantitative likelihood margin.
- A literal independent finite-generator construction proves the required normalization, continuity and path-connectedness. Finite-state Markov trees of every size are instances.

### Literature and novelty

**Already answered in the literature:** convexity of individual logarithmic Voronoi cells is Alexandr–Heaton, *Algebraic Statistics* 12 (2021), Proposition 4 of the primary preprint: https://arxiv.org/html/2006.09431v1; DOI https://doi.org/10.2140/astat.2021.12.75. Gibbs' inequality and affine likelihood comparisons are classical. The connected-region statement is a short credited consequence of that geometry, developed here for Yang's question with explicit support, tie and labeling conditions. It is not presented as a new generic convexity result.

Yang's original §5(a), Figure 4 and Table 4 were inspected. The repository audit covered 456 PRs and 488 branches before this batch, with exact-ID and semantic searches; no earlier Yang question attempt was found. Search scope and limits are recorded in `PRIOR_WORK.md` and `checks/publication_audit.json`.

### Scope and remaining work

Connectedness of a topology model alone does not imply connectedness of its exclusive core. Labels at overlapping degenerate strata, arbitrary nonidentifiable mixtures, unattained maxima and arbitrary compactifications are not settled. The result concerns the continuous frequency simplex; no connectivity theorem for a finite alignment grid or fast global optimizer is claimed.

### Package and verification

One question directory, following `fischer2025-perfect.3-fixing-taxon-extremum`, contains a five-page paper/PDF, an independently agent-reviewed Lean proof draft, 19 exactly aligned standalone Palomar targets, official v0.4 metadata, pinned dependencies, strict comparator configuration and a deterministic submission archive.

Exact rational checks cover 924 segment/competitor comparisons (504 with zero-support cases), 243 finite-tree parameter cases, 1,944 independently computed pattern identities and 561 self-likelihood comparisons. Source synchronization, target signatures, literal definition correspondence, admission scans, metadata schema and archive reproducibility were checked. The PDF was rendered and visually inspected on all five pages.

**Lean is source-reviewed and uncompiled.** No kernel, comparator, NanoDa or external Palomar run is claimed. Mathematical applications outside the formal core are identified in `THEOREM_MAP.md`; the formal statements do not assume the connectedness conclusion or the winning-segment lemma.

Prepared with OpenAI Codex. Original authors have not been contacted.
