# Research log and remaining work

## Selection

Primary catalogue row: `chor2005.5`, from Chor and Tuller, *Maximum likelihood of evolutionary trees: hardness and approximation* (2005), Section 5. The repeated fixed-topology question is `chor2006.3` in their 2006 JACM paper. The row asks about optimal branch lengths on a supplied unweighted topology. This directory reports a restricted algorithmic advance and leaves the general exact-complexity question open.

The coordinating agent checked repository history and existing PR descriptions for prior attempts. No attempt on these fixed-topology rows was found. Work already attempted on `fastdnaml.1`, Tuffley single-character/padding questions, Mossel tempering, and `chor2005.2` global approximation was excluded. This is a repository-attempt check, not a claim that the scientific topic had no prior research.

## Prior work and limits of retrieval

- Chor and Tuller (2005): [doi:10.1093/bioinformatics/bti1027](https://doi.org/10.1093/bioinformatics/bti1027). The original small-ML question was read from indexed primary author material and publisher records.
- Chor and Tuller (2006): [doi:10.1145/1183907.1183909](https://doi.org/10.1145/1183907.1183909). Repeats the supplied-topology optimization question.
- Chor, Hendy, Holland, and Penny (2000): [author-hosted PDF](https://www.cs.tau.ac.il/research/benny.chor/MBE.pdf), [doi:10.1093/oxfordjournals.molbev.a026252](https://doi.org/10.1093/oxfordjournals.molbev.a026252). The full primary paper was read. Multiple likelihood optima obstruct a naive claim of global concavity.
- Foroughmand-Araabi and Goliaei (2026): [arXiv:2611.15784](https://arxiv.org/abs/2611.15784), *Small Maximum Likelihood on Fixed Cavender–Farris–Neyman Trees: An Approximation Scheme and Limits to Fully Polynomial Approximation*. Its primary indexed abstract, dated 11 November 2026, claims a PTAS for the unrestricted CFN problem and excludes a feasible-rational-parameter FPTAS unless RP=NP. The full preprint could not be retrieved in this run; this limitation is explicit, and no result from it is assumed by the proof.
- Papadimitriou and Yannakakis (2000): [doi:10.1109/SFCS.2000.892068](https://doi.org/10.1109/SFCS.2000.892068). Geometric approximate Pareto trimming is established methodology. The draft credits it rather than claiming the generic technique as new.

No exhaustive priority claim is made. In particular, the recent preprint needs full-text checking before a publication-level novelty assertion. The concrete result here is independently derived and is stated with its fixed-`r,k` restriction.

## Approaches stopped or narrowed

1. **Unrestricted exact optimization or hardness.** A reduction proving hardness must respect all continuous branches and the sum over ancestral states. No valid exact-complexity reduction was obtained in a bounded investigation. Multiple local optima are evidence against a concavity shortcut, not a hardness proof. This avenue is parked.
2. **An exact two-pattern endpoint characterization.** Exploratory tiny-instance numerical searches did not establish a uniform theorem over all supplied topologies. No numerical conjecture is promoted to a result. This avenue is parked.
3. **Unrestricted topology with few patterns.** With `k` patterns and `r` states, there are at most `r^k` distinct taxon rows. In unrestricted-topology ML, duplicate rows can be deleted by marginalization and reattached at zero length, giving a simple finite-size reduction. The contribution was therefore narrowed to the supplied fixed topology: identical rows may be arbitrarily scattered, and deleting/repositioning them changes the given topological constraint.
4. **Direct likelihood comparison using huge exponents.** Forming `P_j^c_j` can require work exponential in the binary count length. The final algorithm instead minimizes an integer weighted bin score. The extra one-bin error is explicitly included in the guarantee.

## Established

The final theorem covers every fixed symmetric alphabet and fixed pattern count, with unbounded supplied binary topology and succinct counts. The proof constructs the branch grid, proves matrix-entry domination, proves actual-message range bounds, establishes recursive retained-witness feasibility and approximation coverage, and transfers exact integer root minimization to a relative total-NLL guarantee. No approximation certificate is required as input.

An exact rational reference implementation and independent literal ancestral-state enumeration test the recurrences. Source-level audits compare the generated Palomar statements and definitions. The paper makes the non-mechanized bit-accounting and compactness arguments explicit. Lean compilation was not requested and was not performed.

## Remaining open

The general exact complexity of small ML; an approximation exponent with better dependence on the number of patterns; a practically effective implementation; extension to unequal-rate models, mixtures, or arbitrary missing data; and publication-level priority after full-text review of all relevant recent literature. The current result is a restricted FPTAS, not fixed-parameter tractability in `k`.
