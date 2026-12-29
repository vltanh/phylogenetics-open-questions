# Unequal branches in simultaneous RNA folding and alignment

## Question `sankoff1985.3`

The last sentence of David Sankoff’s 1985 paper asks for a relaxation of structural equivalence that lets improvements in free energies and alignments justify structural differences. In §4, pp. 817–818, Sankoff lists, in sequence order, the endpoints of every external pair and every pair immediately accessible in a multiple loop. Equivalence requires equal list lengths and the same pairing relation on corresponding list positions. The number and type of nested 2-loops and the number of unpaired terms can already vary. Theorem 4 on p. 819 minimizes the two folding energies plus a constrained sequence alignment cost. [Sankoff, *Simultaneous Solution of the RNA Folding, Alignment and Protosequence Problems*](https://doi.org/10.1137/0145048).

A homolog with an extra exterior stem fails that equivalence because the stem contributes two extra external endpoints. An analogous difference occurs when a conserved closing pair surrounds two branches in one fold and only one in the other. The conserved endpoint alignment can still hold. The alteration concerns the folds themselves, beyond the endpoint-alignment relaxation of [`sankoff1985.1`](https://github.com/vltanh/phylogenetics-open-questions/pull/851).

## Published algorithm

Yinghan Fu, Gaurav Sharma and David H. Mathews, *Dynalign II: common secondary structure prediction for RNA homologs with domain insertions*, **Nucleic Acids Research** 42(22), 13939–13948 (2014). Their algorithm jointly folds and aligns two unaligned RNA homologs with pseudoknot-free secondary structures. An inserted domain occupies a contiguous unaligned interval in one sequence and can contain internal base pairs. Equation (2), p. 13940, minimizes

$$
\Delta G_1^\circ + \Delta G_2^\circ + \gamma n_{\mathrm{gap}} + \sum_d (\alpha + \beta x_d),
$$

where the first two terms are nearest-neighbor folding energies, $\gamma$ is the ordinary gap penalty, and $\alpha+\beta x_d$ is the affine cost for a domain of length $x_d$. A favorable fold inside a domain can offset its insertion charge in the total objective. [Dynalign II, Materials and Methods, Eq. (2)](https://academic.oup.com/nar/article-pdf/42/22/13939/17423872/gku1172.pdf#page=2).

Equations (14)–(18) and Fig. 2, pp. 13942–13943, expand the state for two conserved closing pairs. They combine a jointly folded subinterval with a single-sequence fold for an inserted interval. The text after Eq. (18) explicitly allows one closing pair to surround a multibranch loop while its counterpart surrounds a single stem. In that case the recurrence evaluates the single stem using the branch terms of the multibranch energy model. This puts a pair forbidden by Sankoff’s branching condition into the feasible set. [Dynalign II, Fig. 2 and Eqs. (14)–(18)](https://academic.oup.com/nar/article-pdf/42/22/13939/17423872/gku1172.pdf#page=4).

Equations (21)–(26) give exterior-loop analogues. For example, Eq. (22) adds the following candidate to the recursion for two prefixes ending at $i$ and $k$:

$$
\min_{1\le i'<i}\bigl[W5(i',k)+WE1_{\mathrm{single}}(i'+1,i)+\alpha+\beta(i-i')\bigr].
$$

Here $W5(i',k)$ scores the two earlier prefixes and $WE1_{\mathrm{single}}(i'+1,i)$ is the precomputed folding energy for the added interval in the first sequence. The second prefix stays at $k$. Fig. 3B shows this transition. The paper reports $O(N_1^3 N_2^3)$ time and $O(N_1^2 N_2^2)$ space for the full recursions. The implementation restricts candidate alignments and base pairs heuristically. [Dynalign II, Fig. 3 and Eq. (22)](https://academic.oup.com/nar/article-pdf/42/22/13939/17423872/gku1172.pdf#page=5). [Implementation considerations, p. 13944](https://academic.oup.com/nar/article-pdf/42/22/13939/17423872/gku1172.pdf#page=6).

## Scope and earlier methods

This answers the request for a working relaxation of structural equivalence. Dynalign II permits the indicated unmatched domains for two sequences. Its score uses a per-gap cost and a domain cost in place of Sankoff’s general edit score with substitutions. The structural alignment reported by Dynalign II identifies conserved base-pair endpoints. The objective has no nucleotide identity term and the algorithm leaves loop nucleotides unaligned, as stated under “Algorithm,” p. 13940. Interior inserted domains terminate in one or more hairpin stem-loops. The benchmark evaluates secondary structure predictions. On inserted tRNA base pairs it reports 80.8% sensitivity and 91.4% positive predictive value, with 14.4% sensitivity for the original Dynalign. The paper suggests a progressive extension for three or more sequences. Sankoff’s Theorem 6 instead optimizes jointly over a specified phylogeny. [Dynalign II, Fig. 6 and Discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC4267632/). [Sankoff, Theorem 6, pp. 822–823](https://doi.org/10.1137/0145048).

The original 1997 FOLDALIGN used local sequence and pairing scores and excluded branching in the dynamic program. The published 2007 LocARNA objective combines nucleotide alignment scores with scores for matched arcs derived from precomputed pairing probabilities. Dynalign II contributes the explicit thermodynamic treatment of a folded branch that occurs in just one sequence. [Gorodkin, Heyer and Stormo, introduction and Eq. (3), pp. 3725–3726](https://doi.org/10.1093/nar/25.18.3724). [Will et al., Methods, “LocARNA: Efficient Pairwise Local Sequence–Structure Alignment”](https://doi.org/10.1371/journal.pcbi.0030065).

Algorithm and benchmark by Fu, Sharma and Mathews. Question by David Sankoff. Literature cross-check and catalogue curation by OpenAI Codex.
