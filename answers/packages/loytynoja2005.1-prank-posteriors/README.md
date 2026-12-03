# Published insertion-aware alignment with multiple evolutionary regimes

The 2005 Discussion on p. 10562 proposes using the pair-HMM formulation to accommodate multiple evolutionary processes and applying standard tools either to estimate model parameters or to compute posterior probabilities for the resulting alignments. The Methods give a progressive rooted binary guide, affine match and gap states, and extra skip states that prevent earlier inferred insertions from being penalized again. The published PRANK extension carries out the multiple-process and posterior applications. [Löytynoja and Goldman (2005), Methods, Scheme 1, Figs. 1–2 and Discussion](https://doi.org/10.1073/pnas.0409137102)

## Published answer

Löytynoja and Goldman (2008) explicitly extend the insertion-aware algorithm. Their two-level HMM places match and gap states in an upper-level class for each evolutionary regime, with Markov switching between classes. The class determines background frequencies, its substitution process and its gap behavior. For a progressive alignment, conditional ancestral character vectors at one pair stage become inputs higher in the guide tree. The application implements FAST/SLOW and the phase-aware CODON extension in PRANK and shows posterior tracks for pairwise and multiple alignments. [2008 paper, §§2a–c, equations (2.1)–(2.5), Appendix A, §3 and Fig. 3](https://doi.org/10.1098/rstb.2008.0170)

The paper gives two posterior quantities for specified inputs and supplied model parameters.

- **Structure-class posteriors.** Along a selected pair alignment, equations (2.6)–(2.9) sum over latent class paths and compute the posterior that a specific alignment column belongs to a given class. [2008 paper, §2d, pp. 3915–3916](https://doi.org/10.1098/rstb.2008.0170)
- **Pair-stage alignment reliability.** Forward and backward calculations over the full pairwise alignment recursion give the fraction of total score supporting the chosen character match or gap transition, marginalized over classes. At ancestral nodes, with insertion-aware alignment enabled, that calculation skips previously inferred insertions. The scores are local to a pair stage conditional on its child inputs. [2008 paper, §2e, p. 3916](https://doi.org/10.1098/rstb.2008.0170)

WebPRANK implements the two model families and publishes per-node confidence and structure tracks, including for existing alignments. This confirms an operational progressive workflow. Both articles describe output conditional on the guide tree and the participating subalignments. The 2008 examples use empirical composition and specified class parameters. A joint fit of all region, substitution and gap parameters, and a global posterior marginalizing over earlier progressive choices, are separate questions. [webPRANK (2010), Implementation, Results and Fig. 2](https://doi.org/10.1186/1471-2105-11-579)

## Repository search

The repository and all-state PR search used the stable ID, nearby Löytynoja IDs, “webPRANK,” and “progressive multiple alignment.” Open PR #1266 addresses the different loytynoja2003.3 request for structure-specific match and gap emissions in a progressive pair stage. Merged PR #932 addresses a guide-tree failure and the repair in PAGAN. The existing loytynoja2003.2 record concerns supervised ranking among candidate alignments. The sources above supply the original insertion-aware multiregime extension and its two documented posterior outputs. [PR #1266](https://github.com/vltanh/phylogenetics-open-questions/pull/1266) · [PR #932](https://github.com/vltanh/phylogenetics-open-questions/pull/932)

Ari Löytynoja and Nick Goldman posed and implemented the extension. The-Anh Vu-Le directed the catalogue work. OpenAI Codex checked the published source, algorithm and scope.
