# Research audit: whidden2015.3

Audit date: 29 November 2026 (America/Chicago). Base commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Exact source question

Whidden and Matsen, *Quantifying MCMC Exploration of Phylogenetic Tree Space*, Systematic Biology 64 (2015), 472–491, [doi:10.1093/sysbio/syv006](https://doi.org/10.1093/sysbio/syv006), Discussion p. 489. The catalogue asks for methods handling identical and closely related sequences without inflating the tree space, possibly through reversible jump MCMC. The actual discussion suggests removing duplicate rows and expanding each representative into a clade, while noting an ascertainment issue for branch priors. Our obstruction concerns precisely that monophyletic restoration, not every possible conditional reconstruction algorithm.

## Repository audit

The parent inspected 309 remote refs and 470 distinct top-level directories. This agent additionally searched all remote branch contents in README/RESEARCH files for `whidden2015.3`, `PIQMEE`, `identical-sequence` and `duplicate sequence`; there were no matches. Commit-message searches for Whidden, sequence symmetry and PIQMEE found no attempt. GitHub PR search for `whidden2015` in all states returned no PR.

The repository does contain network-symmetry work, notably `vaniersel2026-metropolishastings.1-network-symmetry-counting` and `.3-symmetric-length-priors`. Those are different catalogue questions. We do not claim group quotients, stabilizer corrections or their measure principles as new, and do not copy their proof files. The current work specifically handles observationally exchangeable leaf names and proves an arbitrary-size duplicate-deletion error family.

## Literature searches and findings

Primary-source searches used both search engines, including these queries:

- `Whidden Matsen 2015 identical sequences reversible jump MCMC identical taxa tree space`
- `Bayesian phylogenetic MCMC identical sequences quotient tree symmetry lumping`
- `phylogenetic MCMC identical sequences symmetry quotient`
- `phylogenetic duplicate sequences orbit`
- `phylogenetic identical sequences lumping`
- `PIQMEE duplicate sequences assumption monophyletic exact likelihood`
- `phylogenetic duplicate Rao-Blackwell`
- `phylogenetic trees identical sequences quotient`
- `PIQMEE quotient`, `PIQMEE exact symmetry`

The most relevant later answer is **Boškova and Stadler (2020), PIQMEE**, [doi:10.1093/molbev/msaa136](https://doi.org/10.1093/molbev/msaa136), [full primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7530608/). Its New Approaches and likelihood sections specify one origin per haplotype and no mutation on duplicate continuations; branching and sampling times remain represented. This answers an important restricted version and is explicitly credited in the paper and PR. Our construction retains recurrent substitutions and arbitrary duplicate positions, but achieves less dimension reduction.

**Van Iersel et al. (2026)**, [arXiv:2608.12430](https://arxiv.org/abs/2608.12430), give quotient MH and symmetry corrections for network representations. These principles and ordinary Hastings balance are foundations, not our claimed novelty. The exact full-chart convention is necessary because a generic branch-decorated tree has different stabilizers from its unweighted coloured topology.

**Drummond and Bouckaert (2015)**, *Bayesian Evolutionary Analysis with BEAST*, Chapter 7, [doi:10.1017/CBO9781139095112.008](https://doi.org/10.1017/CBO9781139095112.008), already warn against the idea that duplicate observations represent one individual or can simply be discarded. Our paper gives a quantified model-specific obstruction; the qualitative warning is prior knowledge.

No retrieved source supplied this exact colour-chart implementation, its named-clade formula in this setting, or the arbitrary-m CFN total-variation obstruction. This is a documented targeted search, not an exhaustive novelty certification.

## Scope and unresolved parts

**Overall status: Partial. Scoped statements: Claimed.** Exact observational duplicates with invariant prior information are handled. The original problem's closely related sequences and broader computational gains remain open. We retain all original branch coordinates and all coloured topologies. Neither quotienting nor a finite smoke run establishes faster mixing. No claimed uniform accuracy of duplicate deletion is compatible with the obstruction family.

The final paper includes both an arbitrary normalized long-branch prior theorem and an ordinary iid exponential-prior corollary. The latter integrates the same edge length across both sites, using moments `u = E exp(-2t)` and `v = E exp(-4t)`. Replacing `v` by `u²` would be a different model and is explicitly avoided.
