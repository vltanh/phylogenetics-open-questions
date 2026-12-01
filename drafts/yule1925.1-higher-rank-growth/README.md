# Higher-rank founding reinforces Yule's transient species growth

**Claimed mathematical result, uncompiled Lean draft.** Yule proposed in 1925 that the founding of new families would reinforce the initially high, then declining percentage growth of the expected number of species. His per-genus clock founds a new genus and a species. Extending the same convention to any finite number of ranks, a birth at a rank founds one taxon at every subordinate rank. Starting with a single nested founder, adding a positive-rate rank increases every finite-time instantaneous growth rate and every fixed-window percentage increase of the species mean. [Original question](https://github.com/vltanh/phylogenetics-open-questions/tree/main/questions/yule1925.1) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex)

With two or more positive-rate ranks the instantaneous percentage rate declines strictly from the sum of the clock rates to their maximum. A new clock slower than the old maximum reinforces the transient while preserving the asymptotic exponent. A tie at the maximum adds a polynomial factor. A faster family clock sets the eventual growth rate. All these statements concern growth of the expectation. A sample-path percentage change has a random denominator and requires its own analysis.

The species mean identifies exactly the multiset of positive rates. If there are at most (R) ranks, the first (R) derivatives at the founder suffice. Matching those rates to their rank labels requires further information. The initial slope of every intermediate mean is enough to perform that assignment.

## Evaluating the mean

The algorithm accumulates complete homogeneous coefficients one rank at a time. All retained terms are nonnegative, including when rates coincide. The remainder has an explicit geometric majorant. For rational inputs the script prints enclosing rational bounds as well as a decimal approximation.

```sh
python3 checks/rank_growth.py 1 1/4 1/2 1
python3 checks/verify.py
```

The three-rank example at time one gives mean species count approximately 4.37931747. The independent program checked the Taylor coefficients by iterating the mean-drift matrix and recovered reciprocal-rate polynomials for 363 rate vectors. It also compared the rational enclosures with high-precision evaluations of distinct- and repeated-rate formulas, and checked finite-window reinforcement.

## Prior literature

Yule's equations (21)–(25) give the two-rank case. Page 51 specifically concerns percentage increases across successive time windows. Lambert revisits the original per-genus clock and genus ages and sizes. Polito generalizes the genus and species processes and derives genus-size distributions. Chu and Adami model family abundance using discrete Galton–Watson daughter counts. The repository has separate entries for Yule's fit and catastrophe questions. Searches of existing drafts, prior PRs and the primary literature found no prior statement giving the arbitrary-rank, all-time reinforcement and mean-rate identifiability for the birth mechanism on page 51. [Yule (1925)](https://doi.org/10.1098/rstb.1925.0002) · [Lambert](https://arxiv.org/abs/2409.14536) · [Polito](https://www.vmsta.org/journal/VMSTA/article/137/text) · [Chu and Adami (1999)](https://doi.org/10.1073/pnas.96.26.15017)

## Formalization status

The fourteen [interface targets](lean/palomar/HigherYule/Challenge.lean) correspond to the five manuscript theorems. The [draft source](lean/HigherYule/Main.lean) contains eleven unfinished proof obligations, including transform uniqueness, the calculus and asymptotic arguments, identification and the series tail. It begins from the integrated mean dynamics. The paper derives those dynamics from the stochastic founding process. The Lean files have not been typechecked or kernel-verified. The included Palomar configuration identifies the intended eventual comparison targets. Submission is pending completion of the draft. [Alignment and metadata](lean/palomar/HigherYule/formalization.yaml) · [Credits](docs/CREDITS.md)

The standalone package uses the entire question directory, including its [license](LICENSE). The Lake project is `lean`. The Comparator and metadata paths are `lean/palomar/HigherYule/comparator.json` and `lean/palomar/HigherYule/formalization.yaml`. The manuscript builds with `tectonic docs/paper.tex`.
