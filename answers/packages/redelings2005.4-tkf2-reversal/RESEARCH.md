# Research and novelty audit

## Original question

`questions.tsv`, ID `redelings2005.4`, cites Redelings and Suchard, *Joint Bayesian Estimation of Alignment and Phylogeny*, Systematic Biology 54 (2005), 401–418, Remarks p. 415, DOI [10.1080/10635150590947041](https://doi.org/10.1080/10635150590947041).

The requested object is an operator on pairwise alignments that exchanges the two sequences, preserves their homology relation, and preserves each alignment's **joint** prior probability. The question expressly credits a more complicated TKF1 operator to Holmes–Bruno and reports no published TKF2 operator. This is different from ordinary reversibility of the sequence-valued process and different from plain interchange of displayed alignment rows.

Repository and all-state PR searches found no earlier work on this question ID. The adjacent `redelings2005.3` is marked solved by the 2007 model and was not selected.

## Primary sources inspected

| Source | Relevant evidence and distinction |
|---|---|
| [Redelings–Suchard 2005](https://bali-phy.org/Redelings_and_Suchard_2005.pdf), pp. 403 and 415 | Exact operator requirement; proposed use of branchwise TKF2 laws linked through shared sequence length rather than shared fragment boundaries |
| [Holmes–Bruno 2001](https://www2.stat.duke.edu/~scs/Projects/StructuralPhylogeny/HolmesBruno_Bioinfo2001.pdf), Section 2.1, Figures 7–8 | TKF1 path inversion and descendant-family/HMM formulas; the present operator is a different gap-block construction that directly applies after geometric expansion |
| [Thorne–Kishino–Felsenstein 1992](https://doi.org/10.1007/BF00163848) | Original TKF92 model; original abstract and bibliographic record checked, with exact operational details cross-checked against the later primary descriptions below |
| [Fleißner–Metzler–von Haeseler 2005](https://www.researchgate.net/publication/7673809_Simultaneous_Statistical_Multiple_Alignment_and_Phylogeny_Reconstruction), pp. 548–550 | Author-uploaded full text: exact geometric fragments, stationary geometric fragment count, reversible substitutions, left-parent alignment convention, and α/β/γ interpretation. Already applies TKF2 to trees; general tree use is not claimed as new |
| [Redelings–Suchard 2007](https://www.bali-phy.org/Redelings_and_Suchard_2007.pdf) | Introduces a different row-symmetric fragment law and solves the adjacent branch-length-dependent-prior question. Its contrast with TKF concerns plain row interchange, which the exact example in this package shows can fail |
| [Rivas–Eddy 2015](https://pmc.ncbi.nlm.nih.gov/articles/PMC4676179/) | Distinguishes fragment HMMs and ordinary pair-HMM symmetry; it does not supply the operator sought here |
| [Holmes 2020](https://pmc.ncbi.nlm.nih.gov/articles/PMC7768254/) | Confirms the indivisible-fragment interpretation and marginalization of hidden fragment boundaries |
| [Large–Holmes 2026](https://doi.org/10.64898/2026.05.16.725674), [280-page supplement](https://tkfdp.net/supplement.pdf), A.2.2, A.4.3, A.4.9 | Exact joint TKF92 table agrees with the derived lift. Discusses augmented fragment-level detailed balance and fragment-mark inference. The inspected full supplement does not state a deterministic involution on raw alignments preserving their individual marginal probabilities |

Searches for TKF2/TKF92 reversal, path inversion, and involutions were checked against these primary sources. No prior publication of this particular raw operator or its complete local-kernel criterion was found. This is a documented search result, not a guarantee that no equivalent observation exists elsewhere. The draft claims the explicit operator and criterion; it credits general process reversibility and the published HMM representation.

## Why this resolves the selected question

The input and output are ordinary alignments without fragment marks. The map is deterministic, independent of parameters, preserves both row words exactly in their original orders, and transposes all matched-position pairs. Its equality is for each individual marginal alignment probability. A finite sum over every fragment-boundary mask establishes the connection to the original geometric-fragment TKF2 model; no conditional assumption of that equality is used.

The complete emitted-alignment extension assumes standard independent-site reversible substitution. The result is not an implementation of the entire Redelings–Suchard sampler and does not claim a globally shared fragmentation across branches.

## Strengthening and stopping decision

The result includes a necessary-and-sufficient criterion for general weighted three-state kernels, zero-weight sufficiency, exact leading/trailing and empty cases, zero branch length, the TKF1 limit, arbitrary stationary composition with reversible substitutions, and the exact conditional-weight transformation.

An arbitrary common fragment-length distribution may admit a further extension, but it is not needed for the original question and is not asserted here. Work stopped after completing the direct model theorem, finite checks, independent source review, and submission package, rather than adding a new partial extension.
