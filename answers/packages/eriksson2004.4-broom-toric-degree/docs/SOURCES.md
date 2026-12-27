# Sources and research decisions

Research date: 2026-11-29. Catalogue target: `eriksson2004.4`.

## Primary sources checked

| Source | What was checked |
|---|---|
| Nicholas Eriksson, [Toric ideals of homogeneous phylogenetic models](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf), ISSAC 2004, pp. 149–154, [DOI](https://doi.org/10.1145/1005285.1005308) | Equation (1), Section 1: all nodes observed, uniform root factor omitted, independent transition entries. Section 2, p. 151: degree-n observation for the root with one child carrying n−2 leaves. |
| Nicholas Karl Eriksson, [Algebraic combinatorics for computational biology](https://www.nickeriksson.com/pdf/nke-diss.pdf), Berkeley dissertation, 2006, Chapter 3 | The same model and degree observation remain conjectural here. The title was checked against the dissertation title page. |
| Diaconis–Sturmfels, [Algebraic algorithms for sampling from conditional distributions](https://doi.org/10.1214/aos/1030563990), Annals of Statistics 26(1), 363–397, 1998, Theorem 3.1 | Standard equivalence between a Markov basis and binomial generators of the toric ideal. This is the explicitly cited bridge outside the Lean scope. [University-hosted copy](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Diaconis/Diaconis8.pdf). |
| Hara–Takemura, [A Markov basis for two-state toric homogeneous Markov chain model without initial parameters](https://www.jstage.jst.go.jp/article/jjss/41/1/41_1_033/_article/-char/en), 2011, [DOI](https://doi.org/10.14490/jjss.41.033) | A degree-three upper bound for paths. This does not resolve the broom family with unbounded branching. |

The original n=3 path example already includes the two cubic obstructions at the smallest size. This draft supplies the uniform argument, the complete family of obstructed fibers, the original-variable transfer, and the count of `2(n−2)` required degree-n multidegrees. No novelty is claimed for that individual n=3 computation.

The model has `n` **vertices** and `n−1` edges. Each column has coordinate sum `n−1`; a degree-n relation is a relation between products of n observed-pattern variables. Independent initial-state parameters would add root counts and change the model. The lower bound starts at n=3; the single-edge n=2 toric ideal is zero.

## Bounded novelty search

The source and dissertation were checked directly, together with later work on homogeneous Markov models and the path theorem above. A final web search used:

- `"homogeneous phylogenetic" "degree n" generators`
- `"Eriksson" "broom" "toric"`
- `"homogeneous phylogenetic" "n-2" generators`

The results returned the original paper, its conference abstract, and literature about other phylogenetic or homogeneous-Markov settings. No prior general proof of the specific broom assertion was found in this bounded search. That is a report of search scope, not a guarantee of novelty or a substitute for expert review.

## Rejected route and mathematical limits

An earlier candidate was the K2P consistent-label counting question `sturmfels2005.4`. A direct recurrence looked promising, but the resulting exact formula was already present in Theorem 5 of a [1996 Journal of Computational Biology paper](https://journals.sagepub.com/doi/pdf/10.1089/cmb.1996.3.19?download=true). That candidate was dropped rather than presenting an existing formula as a new result.

For the selected question, the zero-transition face yielded a complete fiber calculation and a uniform lower bound. The work does **not** establish a full broom Markov basis, prove that n is an upper bound on minimal-generator degrees, or settle the separate binary-branching quadratic conjecture. These remain the appropriate next directions. The paper also distinguishes compressed indispensability from the original ring with duplicate columns: the latter can have several degree-n binomials joining the same two components.
