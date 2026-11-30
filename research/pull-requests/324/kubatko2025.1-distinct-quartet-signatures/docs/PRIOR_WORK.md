# Prior-work and selection audit

Audit date: 2026-11-29 (America/Chicago). Base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository coverage

The audit read all **286 pull requests**, open and closed, and all **307 remote branches** (308 local remote refs including HEAD). It searched branch-root directory names, commit messages, PR titles/bodies, and remaining question-ID mentions across branch files, excluding the catalogue rows themselves. No `kubatko2025.1` attempt was found.

Earlier questions were considered first. Previously developed SMRT, METAL-rate, log-det, and SVDQuartets questions were excluded. Three stopped routes were also excluded: `ane2011.1` in existing selection ledgers; `schrempf2016.5` and `.6` in PRs [247](https://github.com/vltanh/phylogenetics-open-questions/pull/247) and [253](https://github.com/vltanh/phylogenetics-open-questions/pull/253). Parallel work continued on the older untouched `schrempf2016.8`, `svdquest.4`, and `springer2020.1`. This newer question was chosen because it yields a complete arbitrary-tree formula and a practical exact computation improvement, without reusing an earlier repository attempt.

## Primary sources inspected

1. [Kubatko, Kong, Webb and Chen (2025), original paper](https://doi.org/10.1093/evolinnean/kzaf008), especially *Computational details*. The question is explicitly about duplicate quartet probability calculations with named node-age parameters. The definition above follows its scope.
2. The article's **Supplementary information**, *Number of unique quartets*: all seven published count rows were independently reproduced. The eight-tip asymmetric Newick in that table omits H; the text, total of 70 quartets and reported count of 35 identify the intended eight-tip caterpillar. This correction is documented rather than silently treated as a seven-tip example.
3. [The authors' simulation repository](https://github.com/lkubatko/Promise-of-Composite-Likelihood): README, tree files and simulation settings were inspected. It supplies simulations, not an alternative closed count formula.
4. [Chifman and Kubatko (2015)](https://doi.org/10.1016/j.jtbi.2015.03.006), source-model parameterization as used by the original article.
5. [Peng et al. (2022)](https://academic.oup.com/bioinformatics/article/38/23/5182/6760259), related quartet age inference; [Kong et al. (2025)](https://academic.oup.com/sysbio/article/74/1/53/7817714), related composite likelihood; and [PhyNEST documentation](https://sungsik-kong.github.io/PhyNEST.jl/dev/), including three-age quartet probability interfaces. These concern evaluation/inference rather than the arbitrary-shape symbolic class count.

## Search queries

Web search used both available search engines, with primary papers checked for technical conclusions. Queries included:

- `"promise of composite likelihood" "unique" "quartet"`
- `"unique quartet" "Kubatko"`
- `"unique quartet subtrees" enumeration formula`
- `"kzaf008" "quartets" number expression`
- `"quartet" "distinct" "speciation times" count`
- `"quartet" "internal nodes" "depth" unique likelihood`
- `"quartet" "composite likelihood" "enumeration" 2026`

No later answer to the specific symbolic count or its depth formula was located. Related work on labelled quartet counts, quartet distances, weighted quartet optimization, and two unlabelled rooted shapes does not answer this equivalence-class question. This is a documented, bounded search and does not establish absolute priority.

## Claims and remaining boundaries

**Claimed:** the arbitrary rooted binary-tree count, output-sensitive enumeration, sample multiplicities, and exact count pooling for the source's symbolic parameter equivalence.

**Not established here:** merging numerical parameter coincidences during optimization; heterogeneous populations on suppressed branches; a full likelihood optimizer; Lean compilation, axiom-check output, or Comparator success. No previously published result is presented as newly proved.
