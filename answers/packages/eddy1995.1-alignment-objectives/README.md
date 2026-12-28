# `eddy1995.1` — Informative objectives for protein alignment

Eddy's Table 2 distinguishes the HMM log-odds score on all 100 sequences from agreement with the structural reference on the subset of known structures. For homeodomains, selecting the best-scoring of ten annealing runs gives 134.31 bits and 61% agreement, while Baum–Welch gives 131.71 bits and 91% agreement. The Discussion proposes improving the objective with information about amino acid substitutions and structure, with Bayesian priors as one route. [Eddy (1995), Table 2 and Discussion, pp. 117–118](https://cdn.aaai.org/ISMB/1995/ISMB95-014.pdf)

## Bayesian emission scoring

Brown et al., whom Eddy cites, learn Dirichlet mixtures for amino acid frequencies in protein alignment columns. Sjölander et al. give the corrected posterior predictive formula. For counts $n_a$ and component parameters $\alpha_{ja}$, the predicted emission probability of residue $a$ is
$\sum_j w_j(\mathbf n)(n_a+\alpha_{ja})/(\sum_b n_b+\sum_b\alpha_{jb})$,
where $w_j(\mathbf n)$ is the posterior probability of component $j$. The component can model amino acids that tend to occur together. The formula also lets the weight of the prior diminish as counts increase. [Brown et al. (1993), pp. 48–50](https://cdn.aaai.org/ISMB/1993/ISMB93-006.pdf), [Sjölander et al. (1996), Eqs. (15)–(17), pp. 333–335](https://doi.org/10.1093/bioinformatics/12.4.327)

GISMO uses Dirichlet mixture priors in scoring and resampling candidate multiple alignments. The priors alter its integrated residue-emission likelihood, and the objective also uses position-specific, data-dependent gap penalties. In Fig. 2, GISMO recovers more reference residue pairs across 408 structure-informed CDD alignments than the five comparison programs by the authors' paired test. It performs worse on the 162 reported BAliBASE 3 sets, with 56 additional sets omitted when GISMO found no statistically significant alignment. The comparison evaluates the complete method, including its gap treatment and sampling strategy. [Neuwald and Altschul (2016), Methods and Fig. 2](https://doi.org/10.1371/journal.pcbi.1004936)

## Structural information in the alignment calculation

MUMMALS replaces a single core match state with helix, strand and coil states, preserving the extra match state for unaligned regions. Structure-labeled training alignments supply distinct residue-pair emissions and state transitions. In a new alignment the structural state is hidden, and the sequence-only posterior feeds the multiple-alignment consistency calculation. The same training protocol and held-out SCOP folds give mean pairwise Q-scores of 0.520 for `HMM_1_1_1` and 0.526 for `HMM_1_3_1`. In the SCOP multiple-alignment test with added homologs those means are 0.644 and 0.650. Q measures the proportion of reference residue pairs recovered. [Pei and Grishin (2006), Fig. 1 and Tables 1–2](https://doi.org/10.1093/nar/gkl514)

HHsearch adds a confidence-weighted secondary-structure log-odds term to the amino acid score of matching two HMM columns. Dynamic programming optimizes the resulting column scores. The comparison of HHsearch 2 and 3 keeps the underlying HMM–HMM method and adds predicted secondary structure for both profiles in version 3. On SCOP-20, Figs. 5–6 show improved alignment quality at the superfamily and fold levels using 3D superposition measures. This evidence concerns the quality of the chosen alignment, separately from homology-search sensitivity. [Söding (2005), Eqs. (10)–(13) and Figs. 5–6](https://doi.org/10.1093/bioinformatics/bti125)

The cited authors developed and tested the objectives. OpenAI Codex checked their scope against the original question and curated the catalogue record.
