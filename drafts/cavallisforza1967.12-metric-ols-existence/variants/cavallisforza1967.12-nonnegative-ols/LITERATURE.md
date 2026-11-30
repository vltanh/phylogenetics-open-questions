# Literature and repository audit

Search performed November 30, 2026.

- Original paper: Cavalli-Sforza and Edwards (1967), *Evolution* 21, 550–570, p. 564, explicitly asks whether a topology with no negative branches can be found following the unconstrained normal equations. https://doi.org/10.1111/j.1558-5646.1967.tb03411.x. Scan: https://matematica.unibocconi.eu/sites/default/files/media/attach/Cavalli-Sforza_et_al-1967-Evolution.pdf
- Felsenstein (1997), *Systematic Biology* 46, 101–111, https://doi.org/10.1093/sysbio/46.1.101: optional constrained fixed-topology least squares, not the existence of a topology on which the unconstrained estimator has nonnegative weights.
- Rzhetsky and Nei (1993), https://doi.org/10.1093/oxfordjournals.molbev.a040056: minimum evolution using ordinary least squares, not the constrained-residual argument.
- Desper and Gascuel (2004), https://academic.oup.com/mbe/article/21/3/587/1079580, Theorem 3: positivity of balanced NNI branch estimates under metric inputs, with a specific balanced weight model. Credit this related positivity result; it does not imply ordinary least squares positivity.
- Susko, Inagaki and Roger (2004), https://doi.org/10.1093/molbev/msh159: constrained and unconstrained global LS can select distinct topologies; unconstrained LS can have negative middle branches.
- Day (1987), *Bulletin of Mathematical Biology* 49, 461–467: global tree-fitting hardness; our algorithm does not optimize over all topologies.

Queries included combinations of "Cavalli-Sforza Edwards negative branches", "ordinary least squares negative branch lengths metric topology existence", "ordinary minimum evolution NNI negative branch lengths", and "triangle inequality OLS phylogeny nonnegative". No exact earlier proof found in retrieved sources; this does not establish novelty.

Repository: catalogue row open with blank known/drafts/works fields at blob 50a1da98a46b37e1828da75c20c819fc547e8276. Exact identifier absent from drafts.tsv and research/pull-requests/question-paths.tsv; code search and all-state PR searches on identifier and negative-branch phrase returned no hits; branch search on cavallisforza returned no hits. Search indexing can be incomplete. The reference directory drafts/fischer2025-perfect.3-fixing-taxon-extremum was inspected on main.
