# `krogh1994.8` — Protein models with nonlocal contacts

Krogh et al. ask for a tractable generalization of their protein-family HMM that can represent statistical dependence between residues separated along the sequence and close in the folded structure. The context is a profile model for alignment and database search, with RNA base-pair models offered as motivation. [Krogh et al. (1994), §4, p. 1529](https://doi.org/10.1006/jmbi.1994.1104)

## Explicit beta-strand dependencies

SMURF starts from a multiple structural alignment and identifies paired beta-strand positions. A profile-HMM term scores individual positions and alignment transitions. An additional term uses empirical frequencies for the amino acid pairs at hydrogen-bonded positions in the beta sheet. The query supplies an unaligned amino acid sequence. In each modeled strand the alignment advances through consecutive match states. The implementation caps gap length at the longest gap in its training alignment plus 20. Multidimensional dynamic programming returns an optimum of the combined energy over the allowed alignments. The authors demonstrate the method on beta-propeller folds. [Menke, Berger and Cowen (2010), Methods and Figs. 4–5](https://doi.org/10.1073/pnas.0909950107)

SMURFLite gives each pair an interleave value based on separation in the primary-sequence order of strands. Its Figure 1 assigns value one to an adjacent strand pair. It drops pairs whose value reaches the chosen threshold, then runs exact dynamic programming for the remaining score under its gap limits. The threshold limits the dependencies the dynamic program must track. At threshold zero all explicit pair terms are dropped. With threshold two and augmented training data, the authors computed all pairings of 1,852 query proteins with 207 beta-structural superfamily templates. Retained strand pairs can still connect residues many positions apart in the sequence. [Daniels et al. (2012), Fig. 1 and §§2.1, 2.5–2.6, 2.10 and 3.1](https://doi.org/10.1093/bioinformatics/bts110)

## A polynomial-time threading class

Xu and Uberbacher give a different exact dynamic program. Its input is a sequence of length $N$ and a structure template with $M$ residues organized into ordered core segments. Alignments place each core contiguously in the query, allowing gaps between cores. The cost includes fixed residue-pair terms for inter-core contacts. Let $C$ count the maximum number of such contacts crossing any cut between consecutive cores. The algorithm runs in $O(21^C NM)$ time, which is polynomial for $C=O(\log(N+M))$. Contacts can span many core segments under this hypothesis. The bound counts simultaneous contacts across a cut. [Xu and Uberbacher (1996), pp. 511–515](https://doi.org/10.1093/bioinformatics/12.6.511)

In Lathrop's general threshold decision problem, the structural template supplies the labeled interaction graph, the scoring scheme includes pairwise amino acid preferences, and gaps can vary in length. This problem is strongly NP-complete. The theorem concerns the unrestricted threading formulation. [Lathrop (1994), Results and Appendix](https://doi.org/10.1093/protein/7.9.1059)

## Pairwise dependencies learned from sequence alignments

MRFalign offers a variant for families without known structures. Each column of a multiple sequence alignment is a vertex, and edge potentials encode correlated residue statistics between pairs of columns. Aligning two family models uses both node and edge scores. The authors' alternating direction method of multipliers repeatedly solves two dynamic programming subproblems and returns a candidate alignment without a general optimality guarantee. This gives a practical sequence-only method alongside the exact results for specified structural templates. [Ma et al. (2014), Methods and Fig. 1](https://doi.org/10.1371/journal.pcbi.1003500)

The cited authors developed the models and proved the algorithmic results. OpenAI Codex checked the question and sources and prepared the catalogue record.
