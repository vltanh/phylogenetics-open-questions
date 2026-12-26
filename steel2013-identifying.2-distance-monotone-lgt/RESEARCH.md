# Research, selection, and provenance

Audit date: **29 November 2026** (user-facing America/Chicago date).
Question: `steel2013-identifying.2`. Overall status: **Partial**.
Scoped new mathematics: **Claimed**, pending specialist and kernel review.

## Why this question was selected

The initial screen covered 229 theoretical questions in the catalogue's
“Duplication, loss, transfer and paralogy” family, 286 PR records including
closed requests, and 308 remote refs at base
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. Twenty-four question IDs had existing
repository work. This question had no matched prior PR or top-level directory
across that census. The sibling packages selected in parallel address different
questions; none of their results are included in this directory.

The five older Steel et al. questions were screened together. `.1` initially
looked tractable, but its requested standard-model caterpillar analysis was
already published in 2013. `.4` also has a substantial answer in a thesis whose
full text the existing catalogue had not read. `.2` retained a concrete
four-species scope, an exact stochastic model, and a plausible route to results
useful for both inference and distance-decay consistency. It was prioritized
over a speculative arbitrary-species attack.

The machine-readable excerpt in `checks/repository-audit.json` preserves the
original catalogue rows and the empty matched-PR/path fields for `.1`–`.5`,
plus census counts and hashes. Exact-ID/path searches were supplemented by
searches for `Steel`, `Sand`, `lateral gene transfer`, `LGT`, `caterpillar`,
`pectinate`, `distance`, and nearby question text in the relevant records.
These are finite negative search results; they cannot rule out hidden,
unpublished, differently named, or unindexed work.

## Primary sources actually checked

| Source | What was available and inspected | Consequence |
|---|---|---|
| Steel, Linz, Huson and Sanderson (2013), *Identifying a species tree subject to random lateral gene transfer*, [DOI](https://doi.org/10.1016/j.jtbi.2013.01.009), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lgt_arxiv.pdf) | Full primary manuscript, especially extended-model definition, three-taxon Proposition 4, four-taxon analysis and future-work questions. | Controls the exact symmetric rate model and question scope. Provides older three-taxon background, standard fork anomaly and the consistency framework. |
| Sand and Steel (2013), *The standard lateral gene transfer model is statistically consistent for pectinate four-taxon trees*, [DOI](https://doi.org/10.1016/j.jtbi.2013.07.002), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/sand.pdf) | Full primary manuscript, including the remaining caterpillar cases. | **Answers `.1` in the literature.** Its constant standard-rate result is not the new monotone-distance theorem claimed here. |
| Shuqi Yu (2023), *Some inference problems on networks with applications*, [university PDF](https://asset.library.wisc.edu/1711.dl/LVMZB3MV4CUGM9B/R/file-995bb.pdf) | Full primary thesis downloaded and text inspected. Chapter 3, Theorem 3.2.1 and Corollaries 3.2.1–3.2.2, printed pp. 72–73. | **Answers standard-model arbitrary-species identifiability**, including finite integrable time-only rates. This corrects the catalogue's note that the thesis could not be read. It does not prove monotone distance-dependent majority consistency. |
| Kubatko, Linz and Wicke (2026), *Revisiting a random model of lateral gene transfer in phylogenetics*, [arXiv:2607.14653](https://arxiv.org/abs/2607.14653) | Indexed primary abstract and primary author-page links. Direct PDF/HTML access was disabled during the audit; full text was **not** reviewed. | The abstract describes two- and three-species models with constant transfer rate. It does not state the four-species distance-dependent cone or ratio results claimed here. The inaccessible full text limits the novelty audit. |
| van Dijk, van Brummelen and Boucherie (2018), *Uniformization: Basics, extensions and applications*, [DOI](https://doi.org/10.1016/j.peva.2017.09.008), [author repository PDF](https://ris.utwente.nl/ws/portalfiles/portal/24801192/2018_XDijkBrummelenBoucherie_S0166531617301451_main.pdf) | Primary institutional record/abstract and indexed primary paper. | Standard Poisson uniformization, including time-inhomogeneous extensions, is credited background, not a novelty claim. |
| Hoeffding (1963), *Probability inequalities for sums of bounded random variables*, [publisher DOI](https://doi.org/10.1080/01621459.1963.10500830) | Publisher record/abstract verified. | The finite-sample inequality is an application of the standard bounded-sum theorem, not a new concentration result. |

## Literature search coverage

Both available search indexes were used, with the stronger index used to verify
primary sources and fill gaps. Queries included combinations of the original
paper title and authors, `standard lateral gene transfer pectinate four-taxon`,
`extended lateral gene transfer distance dependent four taxa`,
`distance dependent lateral gene transfer statistical consistency`,
`lateral gene transfer decreasing distance R*`, `Yu 2023 gene tree
identifiability`, and the specific 2026 arXiv identifier. Follow-up searches
covered later citations and exact title matches for the resolved standard case.

No retrieved source stated the arbitrary-integrable monotone-distance
caterpillar cone, the sharp universal `3/2` fork bias condition, or the fixed-tree
exponential-decay corollary. The two-coordinate constant-rate diagonalization
and the general CTMC technique alone would not justify novelty. The proposed
contribution is the exact distance-ordered generator analysis, its cone,
uniform finite/integrable-profile guarantees, and sharp rate-ratio boundary.

## What is new, inherited, and left open

**New claims in this draft:** the five-coordinate literal generator and cone
for arbitrary ordered time-varying rates; strict caterpillar majority gaps;
the unconditional earlier-cherry fork guarantee; the sharp universal `3/2`
late-cherry bias bound; the equal-near-rate phase boundary linked to the exact
flow; and the explicit fixed-four-species exponential-decay sufficient bound.
The reduced finite-state evaluator is provided as a practical consequence.
No minimality claim is made for the reduced state dimensions.

**Inherited facts:** the independent Poisson replacement model and older
three-taxon consistency; the standard fork anomaly; standard-model caterpillar
consistency; standard/time-only identifiability; uniformization, approximation
of finite-state linear flows, rooted-triple reconstruction, and standard
independent-sample probability bounds. Sources and formalization dependencies
identify these explicitly.

**Not completed:** a structural necessary-and-sufficient criterion for every
arbitrary time-varying fork profile; arbitrary-species consistency under fast
distance decay; unrestricted distance-dependent identifiability; combined LGT,
duplication/loss, incomplete lineage sorting or gene-tree estimation error;
correlated gene histories. No answer to the strong-inconsistency question `.3`
is asserted: a misleading individual triplet does not itself establish a
positively misleading fully reconstructed tree.

## Verification and authorship provenance

The research agent developed the literal generator, found the cone, and wrote
the paper, Lean draft and checker. A separate parent agent independently
rederived the five drift equations from all 24 injective placements, checked
the cone identities and sharpness argument, and reviewed the source proofs.
The parent suggested the exponential-decay and sampling-margin consequences;
the generator reduction and full-profile positivity remained the central work.
The exact closed form and phase factorization were independently checked.

The numerical checker constructs the full 27-state process from donor/recipient
events, separately from the reduced evaluator. SymPy verifies the literal
identities. Exact rational alternating Taylor bounds establish the strict
counterexample. Floating-point comparisons are labeled accordingly.
The static package checker verifies verbatim shared definitions, all target
types, absence of proof admissions outside the Challenge, official metadata
schema validity and toolchain pins. It cannot check Lean elaboration.

The formal development is **uncompiled** as requested. There is no claim of
machine-verified Lean correctness, no actual extracted axiom inventory and no
claim of Palomar submission or acceptance. Its intended standard-axiom policy
is in the Comparator configuration; a future `#print axioms` script is included.
The mathematical draft is AI-generated and has not received specialist human
review; maintainer authorship attribution is intentionally unassigned.
