# Prior work, selection, and source correspondence

## Repository audit

The coordinated audit inspected the 236 Statistical alignment rows in `questions.tsv`, all fetched remote branch histories and path inventories, historical text matches, and all 286 pull requests returned by an all-state GitHub search. A direct all-history path search for `ezawa2016-continuoustime.1` was empty. Neither that ID nor a matching anchored balanced-deletion construction appeared in the historical text audit. The baseline was `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The audit excluded prior attempts regardless of whether they had merged. The eight question IDs with prior question directories or PRs were:

| ID | Prior PR |
|---|---|
| `thorne1991.2` | [158](https://github.com/vltanh/phylogenetics-open-questions/pull/158) |
| `allison1994.3` | [53](https://github.com/vltanh/phylogenetics-open-questions/pull/53) |
| `hein2000.8` | [257](https://github.com/vltanh/phylogenetics-open-questions/pull/257) |
| `redelings2005.4` | [254](https://github.com/vltanh/phylogenetics-open-questions/pull/254) |
| `rivas2008.2` | [256](https://github.com/vltanh/phylogenetics-open-questions/pull/256) |
| `zhai2017.2`, `zhai2017.7` | [31](https://github.com/vltanh/phylogenetics-open-questions/pull/31) |
| `maiolo2018.1` | [164](https://github.com/vltanh/phylogenetics-open-questions/pull/164) |

The initially attractive GeoPIP summation and Markov-category questions were therefore abandoned before any new package was prepared. Historical references to other questions were also checked for abandoned substantive attempts, rather than assuming that absence of a directory implied an untouched problem. A compact machine-readable receipt is [checks/research-audit.json](checks/research-audit.json).

## Literature searched

The original full article and erratum were read, including Results R6 and discussion R9. Searches combined the article title and author with `factorability`, `factorization`, `necessary`, `counterexample`, `context dependent`, and later indel work; additional searches covered pure-death processes with identical marginals and balanced rates on subset lattices. Broader Markov-chain algebra was treated as background, not a novelty claim.

| Primary source | What it establishes and how it is used |
|---|---|
| [Ezawa 2016, original article](https://link.springer.com/article/10.1186/s12859-016-1105-7), R6 and R9 | The open question, locality conditions, and exact isolated-local-history factors. The construction addresses factorization conditional on one ancestor. |
| [Ezawa 2016, erratum](https://link.springer.com/article/10.1186/s12859-016-1282-4) | Corrections to displayed formulas; no replacement of the locality conditions or resolution of their necessity. |
| [Holmes 2017, Solving the master equation for Indels](https://link.springer.com/article/10.1186/s12859-017-1665-1) | Later synthesis of indel master-equation methods and Ezawa's factorization work. No matching fixed-ancestor nonlocal counterexample was located there. |
| [Norris 1997, Markov Chains, Chapter 2](https://www.cambridge.org/core/books/abs/markov-chains/continuoustime-markov-chains-i/00C95FC76647CF9B2E6276DC8DA89707) | Standard finite-state CTMC interpretation of the forward equation. The paper proves the needed triangular uniqueness directly. |
| [Holmes 2020](https://pmc.ncbi.nlm.nih.gov/articles/PMC7768254/), DOI `10.1534/genetics.120.303630` | An insertion-to-deletion transition already addresses the length-correlation modeling direction of `demaio2021.3`. That alternative was not packaged as a new result. It also substantially addresses the older `miklos2004.1` direction reviewed by the parallel team. |

No matching model-specific counterexample or complete balance characterization was located in this search. That is a bounded literature result, not an assertion that all probability literature has been exhausted. Independent-deletion formulas, finite forward equations, and row/column balance algebra are established mathematical tools. The contribution is their exact application to Ezawa's isolated-history criterion, the complete restricted generator class, and the explicit ancestor-dependent failure boundary.

## Exact connection to the original question

Place immutable distinguishable anchors between the mutable ancestral sites. The original rate grammar allows context-dependent rates; insertions and all other events can have rate zero. Each permitted event deletes one mutable site, leaving its two boundary anchors intact. All endpoint alignments are uniquely determined by survivor sets.

Ezawa's condition (i) says the rate of an event must not depend on state outside its local region. In the three-site family, deleting site 1 has rate one at the full ancestor and rate `1+ε` after remote site 3 is deleted. Its own anchored region is identical, so `ε ≠ 0` directly violates the condition. The total exit rate remains the number of survivors, so each deletion changes that rate by `−1`, satisfying condition (ii).

The factor required in R6 is the probability of the isolated local history divided by the global no-event probability. For one deletion, no other history can yield that endpoint in this model: there are no insertions or hidden insertion–deletion excursions. Its probability is `exp(−nt)(exp(t)−1)`, so the quotient is exactly `exp(t)−1`. The product of these specific quotients equals every full-ancestor alignment probability. The two possible orders of deleting sites 1 and 2 have rate products `1+ε` and `1−ε`, and their sum is two; the general history-weight lemma gives the corresponding factorial identity for all states.

The counterexamples form an interval and have strictly positive allowed rates for `|ε|<1`. They are not isolated parameter points. They do satisfy linear constraints, so the paper does not claim openness under arbitrary perturbations. Starting the identical process from a two-site ancestor fails the required factorization by the positive gap proved in Proposition 4.1. This explicitly distinguishes fixed-ancestor factorization from a statement uniform over all ancestral states.

## Why this problem was selected

The question is ten years old and had no repository attempt. A finite exact construction could settle a substantive counterexample branch without an uncontrolled approximation. The result grew from one example to an all-size necessary-and-sufficient generator criterion, a complete three-site classification, a minimality theorem within that class, and an exact failure formula outside the specified ancestor. General insertion–deletion classification and all-ancestor necessity were left open rather than replaced by unrelated generic hardness statements.
