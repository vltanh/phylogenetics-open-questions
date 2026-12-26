# Source and novelty audit

Question `dialign-t.1` (2005) asks for an objective that better approximates random occurrence while accounting for consistency. No matching prior question PR was found in the complete supplied round-two PR audit.

- Subramanian et al. (2005), DOI10.1186/1471-2105-6-66, Background: “Objective functions for sequence alignment” and “Reducing the influence of isolated local similarities.” Full paper: https://webdoc.sub.gwdg.de/pub/med/2007/biomed/2005-subramanian.pdf ; publisher https://link.springer.com/article/10.1186/1471-2105-6-66 . Crucial detail: P(f) is a scan probability for finding a fragment with at least the observed raw score anywhere in random sequences of the same lengths. It is not merely a fixed-position pairwise tail.
- Subramanian et al. (2008), DOI10.1186/1748-7188-3-6, DIALIGN-TX, Section2: retains the same fragment score and consistent-set objective.
- Corel, Pitschi and Morgenstern (2010), DOI10.1093/bioinformatics/btq082, Sections1–3 and discussion. Consistency is simultaneous representability in one sequence-order-preserving alignment. Fragment incidence edges connect residue sites, and connected components of a consistent fragment system are partial columns. Their new heuristic improves biological results without improving the DIALIGN objective, motivating new objectives rather than only stronger optimization.

The proposed result is a certified first-moment scan bound and selection-calibrated objective. It does not claim an exact scan probability. It separates compatible-placement multiplicity from shared-letter dependence, uses a scalar score tail to account for adaptive threshold selection, and adds a predeclared shape catalogue/prior for adaptive shape selection. Ordered row blocks are labeled and may be adjacent (zero intervening gap). Their internal coordinates and the entire fragment incidence are fixed; equal occupied lengths alone do not define a shape.

Primary background for the algorithm/hardness boundary:

- Jaeger, Vertigan and Welsh (1990), *On the computational complexity of the Jones and Tutte polynomials*, Mathematical Proceedings of the Cambridge Philosophical Society108(1):35–53, DOI10.1017/S0305004100068936. Exact Tutte evaluation at(5,2) is #P-hard. The new source-model reduction realizes every graph by actual length-one fragments on one-letter DNA sequences; no arbitrary unrealizable Potts factors are assumed.
- Generic finite-variable elimination and finite union bounds are credited mathematical background. The source correspondence, compatible-placement count, exact null model, calibrated scan statistic and concrete graph realization are the contribution claimed here.

No source author was contacted. Bibliographic priority remains subject to expert review. The read sources do not establish the proposed joint probability/placement calibration.

## Additional adjacent literature and audit limits

Tomovic and Oakeley (2007), DOI 10.1093/bioinformatics/btm366, *Quality estimation of multiple sequence alignments by Bayesian hypothesis testing*, Sections 1–2, evaluates already-generated ungapped alignments using column models. It credits earlier entropy-tail/FFT work. This supports treating fixed-column significance calculations as established background; it does not provide the exact compatible-fragment placement count or the adaptive shape-catalogue guarantee proved here. Primary full text: https://academic.oup.com/bioinformatics/article/23/18/2488/240708 .

Follow-up searches used both search systems with combinations of DIALIGN, joint probability, consistency, random occurrence, objective and combinatorial constraints. They retrieved the original 2005 paper, DIALIGN-TX 2008, the 2010 consistency paper, adjacent statistical alignment work, and descriptions of the unchanged fragment objective. No retrieved primary source established this combined shape-placement/tail calibration. This is a bounded literature audit, not a proof that no related result exists.

A dissertation titled *Segment-based Multiple Sequence Alignment* surfaced at https://publikationen.uni-tuebingen.de/xmlui/bitstream/handle/10900/49245/pdf/Diss.pdf?sequence=1 . The browser route returned 403 and direct retrieval returned 503; its full text was not read. No novelty conclusion is inferred from that inaccessible item. No source authors were contacted.

## Selection and remaining work

The supplied round-two PR audit contained no prior work for `dialign-t.1`; the question is 21 years old at the draft date. The tractable target is a certified null objective with a source-faithful exact computation, rather than an exact probability for every possible scan. Fixed-position equality-constraint counting alone was rejected as too weak: the final model includes arbitrary finite alphabets, nonuniform rational row backgrounds, integer asymmetric scores, cycles, actual placement multiplicity and adaptive selection. The whole source scan probability, useful catalogue design, tighter dependence corrections and biological validation remain open.
