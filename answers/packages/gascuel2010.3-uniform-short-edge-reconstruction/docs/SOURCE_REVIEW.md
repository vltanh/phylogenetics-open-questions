# Source and priority review

The finite-tree result addresses the short-edge assertion of `gascuel2010.3`.
The multistate Yule critical ratio requires separate analysis.

## Primary sources inspected

| Source | Relevant content | Consequence for this draft |
| --- | --- | --- |
| Gascuel and Steel, *Inferring ancestral sequences in taxon-rich phylogenies*, Mathematical Biosciences 227 (2010), 125–135. [DOI](https://doi.org/10.1016/j.mbs.2010.07.002), [author preprint](https://arxiv.org/abs/1004.1212) | Proposition 2.1 is a two-state bound using the maximum edge length. Conjecture 2.4 asks for a multistate analogue and separately for a Yule critical-ratio result. | The first assertion is the exact target. No implication from small average edge length is claimed. |
| Steel and Székely, *Teasing apart two trees*, Combinatorics, Probability and Computing 16 (2007), 903–922. [Primary DOI](https://doi.org/10.1017/S0963548307008656) | Earlier two-state parsimony reconstruction bound used by Gascuel–Steel. | Credited as two-state background. The DOI was checked against Cambridge's record. |
| Yang, Li, Dong and Grünewald, *Analysis on the reconstruction accuracy of the Fitch method for inferring ancestral states*, BMC Bioinformatics 12 (2011), 18. [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3030536/) | Multistate recurrence analysis and special balanced/comb tree families. | The recurrence itself is prior work. Our claim is the explicit, arbitrary-tree, arbitrary-channel uniform bound. |
| Herbst, Li and Steel, *Quantifying the accuracy of ancestral state prediction in a phylogenetic tree under maximum parsimony*, Journal of Mathematical Biology 78 (2019), 1953–1979. [Author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lina.pdf), [DOI](https://doi.org/10.1007/s00285-019-01330-x) | Section 1.1 fixes expected-substitution length; Theorem 5 and Corollary 3 give multistate inequalities; Theorem 6 is a deterministic substitution-spectrum condition. | No maximum-edge uniform bound was located in the inspected paper. These distinct results are cited, not repackaged. |
| Gascuel and Steel, *A Darwinian uncertainty principle*, Systematic Biology 69 (2020), 521–529. [DOI](https://doi.org/10.1093/sysbio/syz054), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/syz054.pdf), [Dryad appendix](https://doi.org/10.5061/dryad.6p55sp3) | Theorem 2 already gives fixed-height Yule consistency as birth rate grows, using a two-state coupling and differential equations. | That Yule sufficiency and the coupling idea are expressly credited. They are not new claims here. |

## Scope of the Yule clause

The original Conjecture 2.4 asks for an analogue of Theorem 2.3 with the critical ratio `λ/μ = 6` replaced by some `c′_r > 0`. Theorem 2.3 holds the rate ratio fixed and considers `t → ∞`, including a below-threshold limit at chance accuracy. In contrast, the published 2020 Theorem 2 fixes tree height and sends the number of leaves, through the birth rate, to infinity. Its two-state coupling and differential-equation sketch establishes the latter consistency result; the displayed theorem does not state the full former phase transition. These different limits should not be conflated. We therefore say **not resolved here**, without asserting that the Yule clause is globally open. Its complete prior-work status requires inspection of the full appendix.

A final public-source search checked author publication pages, the published PMC/OUP article, arXiv and bioRxiv listings, and the exact appendix filename. No independently accessible full appendix was located.

## Priority limitation

The 2020 supplementary appendix is named `OnlineAppendixRevised_GascuelSteel_USYB-2019-012.pdf`, Dryad file 104982. Its public metadata identifies a 334,250-byte file with MD5 `d79f612f395783bf7f6a794c154a527d`. The public file URL returned HTTP 403; the API-linked download returned HTTP 401 in this session. Its full proof was therefore **not inspected**. A priority review against that appendix is required before asserting publication novelty. The accessible article establishes fixed-height Yule high-birth consistency; it does not state the present arbitrary-finite-tree estimate or the full fixed-ratio critical-transition assertion. Absence from that accessible text is not proof of novelty.

The draft retains the finite-tree result as **Claimed** rather than treating a search as a novelty certificate. Its explicit contributions are the two-error barrier, constants independent of alphabet size, heterogeneous statewise channels, and optimal first-order error coefficients: 1 for ordinary uniform ties and 2 for unambiguous recovery. Standard Fitch optimality, Markov factorization, probability calculus and induction are background.
