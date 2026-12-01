# Source fidelity and prior work

## Catalogue and original question

- Question: `thorne1991.2`, Statistical alignment, [questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv).
- Primary article: Jeffrey L. Thorne, Hirohisa Kishino, Joseph Felsenstein, *An evolutionary model for maximum likelihood alignment of DNA sequences*, Journal of Molecular Evolution 33 (1991), 114–124, [DOI 10.1007/BF02193625](https://doi.org/10.1007/BF02193625).
- Accessible original scan: [University of Wisconsin](https://pages.stat.wisc.edu/~larget/phylogeny/Thorne-Kishino-Felsenstein-JME-1991.pdf).

Pages 117–118 supply the ordered ancestral-link transition factors. Pages 120–121 distinguish the sum approach from the indirect method and describe alternating fixed-alignment fitting and re-alignment, stopping when the alignment is unchanged. The numerical optimizer may return a nonoptimal fit. This package preserves the fixed-alignment objective and does not replace it by the sum likelihood.

## Model correspondence

| Published object | Concrete source definition |
| --- | --- |
| An immortal link followed by inserted descendants | `History.prefix`; factor `I B^k` times descendant frequencies. |
| Surviving ancestral link with a homologous descendant and insertion tail | `Block.kept`; factor `π_a P_ab H B^k` times tail frequencies. |
| Deleted ancestral link with no surviving descendants | `Block.extinct`; factor `π_a E`. |
| Deleted ancestral link with a nonempty surviving descendant block | `Block.replaced`; factor `π_a π_b N B^k` times tail frequencies. |
| Stationary ancestral length distribution | `(1−ρ)ρ^m` in `rawLikelihood`. |
| Original indel factors in deletion time units | `standardIndel`. |
| Fixed rational ratio `ρ=a/b`, `x=exp(−u/b)` | `rationalIndel`, with equality proved by `rational_reparametrization`. |
| Fixed-alignment parameter estimate | Global profile fit on the explicitly stated square, or a separately certified global fitting error. |

The fifth and sixth features must remain distinct: a surviving mismatched pair and a deleted link's replacement head have different indel factors. A generic match/mismatch/gap likelihood that merges them would not establish the result for the source model.

The formulas are independently cross-checked against Gerton Lunter, Alexei J. Drummond, István Miklós and Jotun Hein, *Statistical alignment: recent progress, new applications, and challenges*, [author-hosted chapter](https://www.chg.ox.ac.uk/~gerton/papers/chapter.pdf), equations (1.5)–(1.10). Ordered histories are not identified with homology structures obtained by summing exchangeable column orders.

## Prior results that are explicitly credited

- Brown, Della Pietra, Della Pietra and Mercer (1993), *The mathematics of statistical machine translation: parameter estimation*, [ACL Anthology](https://aclanthology.org/J93-2003/), p. 293: finite Viterbi-training convergence. The generic finite-state argument is old.
- Pachter and Sturmfels (2004), *Parametric inference for biological sequence analysis*, [DOI 10.1073/pnas.0406011101](https://doi.org/10.1073/pnas.0406011101): finite feature and polytope methods for sequence inference. Generic finite-feature inference is old.
- Shay Cohen (2011), *Computational Learning of Probabilistic Grammars in the Unsupervised Setting*, CMU-LTI-11-016, [thesis](https://lti-web-prod-vip.andrew.cmu.edu/people/alumni/alumni-thesis/cohen-shay-thesis.pdf), §3.5: a polynomial fixed-grammar Viterbi-training algorithm via the Minkowski semiring. No generic polynomial global-training claim is made here.
- Ian Holmes (2005), *Using evolutionary Expectation Maximization to estimate indel rates*, [DOI 10.1093/bioinformatics/bti177](https://doi.org/10.1093/bioinformatics/bti177): latent-history statistics and evolutionary EM. Its marginal/EM fitting objective differs from the fixed ordered alignment considered here.
- Lam and Meyer (2010), *Efficient algorithms for training the parameters of hidden Markov models using stochastic expectation maximization (EM) training and Viterbi training*, [DOI 10.1186/1748-7188-5-38](https://doi.org/10.1186/1748-7188-5-38): further Viterbi-training background.

Targeted primary-source searches and independent agent review found no matching explicit TKF91 six-count bound combined with the literal boundary obstruction and canonical representative guarantee. This bounded search is not a proof of novelty. The package deliberately states a narrow contribution and records unresolved interpretations of the original question.

## Interpretation boundaries

The original continuous-time transition formulas are concrete starting definitions. The draft does not reconstruct the birth–death stochastic process from first principles. Base frequencies are fixed and positive in the biological statement. The rate ratio is fixed and rational for compact attainment; its zero limit is included algebraically. The two fitted dimensionless time products vary independently. Saturation endpoints are limits, not finite parameter estimates.

The one-mismatch witness proves that a fixed-alignment fitting step can fail to attain a maximum on the finite-product domain. It is not a construction of cycling numerical iterates. The two `AA → A` histories prove that distinct literal alignments can tie for every parameter; no assertion that this witness alone forces a global alternating cycle is made.

Selection history and unsuccessful parallel attempts are recorded separately in [research-selection.md](research-selection.md) and [checkpoint.md](checkpoint.md).
