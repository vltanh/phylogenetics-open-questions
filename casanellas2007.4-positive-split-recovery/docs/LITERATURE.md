# Literature and duplicate audit

Question: `casanellas2007.4`, theoretical, Spectral and algebraic reconstruction algorithms. It asks to use phylogenetic invariants for recovering model parameters, not only topology.

## Finding

**The broad feasibility request is already answered in the literature under substantial hypotheses.** The present package is an attributed reconstruction and formalization draft, not a new solution. Its overall status is Partial because its explicit formal domain is positive independent split channels, with CFN and continuous-time K3P interpretations; it does not implement every published general-Markov recovery result.

| Primary source | What it establishes / relation |
| --- | --- |
| Casanellas and Fernández-Sánchez, *Performance of a New Invariants Method on Homogeneous and Nonhomogeneous Quartet Trees* (2007), https://doi.org/10.1093/molbev/msl153 | Source discussion proposing parameter recovery. |
| Székely, Erdős, Steel and Penny, *A Fourier inversion formula for evolutionary trees* (1993), https://doi.org/10.1016/0893-9659(93)90004-7 | Explicit Fourier inverse identities for K3P, predating the catalogue question. |
| Székely, Steel and Erdős, *Fourier calculus on evolutionary trees* (1993), https://doi.org/10.1006/aama.1993.1011 | General finite-group Fourier/Hadamard tree reconstruction; author manuscript https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/fourier.pdf . |
| Allman and Rhodes, *Quartets and parameter recovery for the general Markov model of sequence mutation* (2004), https://doi.org/10.1155/S1687120004020283 | Unique tree and model parameters consistent with quartet data under technical polynomial equality/inequality conditions; does not say quartet data certify the complete joint distribution. |
| Matsen, *Fourier transform inequalities for phylogenetic trees* (2009), https://doi.org/10.1109/TCBB.2008.68 ; https://arxiv.org/abs/0711.3492 | Propositions 3.3 and 3.4 recover edge Fourier parameter squares; positivity selects roots. Complete edge-parameter inequalities accompany invariants. |
| Sumner et al., *A tensorial approach to the inversion of group-based phylogenetic models* (2014), https://doi.org/10.1186/s12862-014-0236-6 | A later general inversion treatment, further ruling out novelty for generic positive group-based inversion. |
| Kosta and Kubjas, *Maximum Likelihood Estimation of Symmetric Group-Based Models via Numerical Algebraic Geometry* (2019), https://doi.org/10.1007/s11538-018-0523-2 ; https://pmc.ncbi.nlm.nih.gov/articles/PMC6342846/ | Section 2 states positive-domain injectivity and Propositions 1–2 explicitly repeat Matsen's local inverse formulas; equations and inequalities have distinct roles. |

Primary-source searches were made on November 29, 2026 (America/Chicago), including exact source titles and combinations of `parameter recovery`, `invariants`, `Kimura`, `inverse`, and `positive group-based`. This is a documented search, not an exhaustive novelty certification.

## Repository duplication

The coordinating audit checked current `main` at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, all fetched history/heads, and all 286 pull requests including closed ones. No prior attempt at this exact catalogue ID was found. The closely related older `rius2005.3` row is not separately packaged. `SELECTION_AUDIT.md` records the family-wide decision.

## Rejected routes

- `rius2005.1` / `casanellas2007.2` arbitrary-taxa invariant reconstruction already have major follow-up: Casanellas–Fernández-Sánchez, *Relevant phylogenetic invariants of evolutionary models* (2011), https://doi.org/10.1016/j.matpur.2010.11.002 , https://arxiv.org/abs/0912.1957 .
- `holland2013.2`: merely adding quartet weights to placement is not new. Zhang–Mirarab (2022), *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees*, https://doi.org/10.1093/molbev/msac215 , explicitly solves weighted quartet placement.
- Weighted final Z-closure split lengths also predate that request: Huson et al. (2004), *Phylogenetic super-networks from partial trees*, Section 5 already discusses minimum, average, and rescaled source-edge weights. The more substantive issue of weights affecting split generation was not resolved here. Generic fuzzy/Horn closure weighting would not by itself justify a new phylogenetic result.
