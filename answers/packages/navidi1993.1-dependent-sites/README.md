# Phylogenetic substitution with two evolving flanking bases

## Original formulation

Navidi, Churchill and von Haeseler's Assumptions 2.1–2.3 make sites independent, use one tree across sites and impose conditional independence across lineages given the ancestral base at a site. Equation (2.1) assigns a $4\times4$ transition matrix to each branch. Equation (2.2) sums over the unobserved internal bases. The paragraph following (2.2) proposes that the substitution probability at an interior site can use the identities of the immediately preceding and succeeding bases. The $4^2=16$ possibilities are contexts indexing the central base's $4\times4$ matrices. The original data are aligned sequences and the model concerns substitutions. [Navidi, Churchill and von Haeseler (1993), §2, pp. 544–545](https://doi.org/10.2307/2532566) · [Publisher PDF in the companion library](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/dc4b67075dd3221ed5a814b3513e64f0f30103c8/papers/lean4-phylo-algebraic/navidi1993/paper.pdf)

## The discrete-time construction

Hwang and Green give a model on a rooted tree that lets substitution probabilities depend on the two flanking nucleotides, the branch and position in the sequence. They subdivide branches into small time steps and use the current sequence to set the contexts for the next step. Baele, Lemey and Vansteelandt give the central-base transition probabilities explicitly for each of the sixteen contexts and discuss using a single step on each branch or subdividing it. Their reported example shares the context-dependent substitution parameters among branches and imposes reverse-complement symmetry. Hwang and Green estimated lineage-dependent parameters in a 19-species mammal alignment. [Hwang and Green (2004), Methods, pp. 13994–13996](https://doi.org/10.1073/pnas.0404142101) · [Baele, Lemey and Vansteelandt (2013), Methods, pp. 3–4](https://doi.org/10.1186/1471-2105-14-85)

On a fixed-length alignment, write $M_e^{\ell,r}(a,b)$ for the central-base transition on branch $e$ at one step with flanking bases $\ell,r$. In the one-step formulation, with a specified convention for the ends, the sequence kernel from $x$ to $y$ is
$$
K_e(x,y)=\prod_i M_e^{x_{i-1},x_{i+1}}(x_i,y_i).
$$
Every row sums to one because each factor sums to one over its new central base. After subdivision, the next step uses the flanks in the newly generated sequence. Navidi's tree likelihood then sums over internal **sequences** with the whole-sequence kernels on the edges. When the matrices ignore the flanks and the root law factors over sites, the likelihood factors over columns as in (2.2). This makes explicit how the published model implements the proposed sixteen matrices. [Baele et al. (2013), pp. 3–4](https://backoffice.biblio.ugent.be/download/4241365/4241419#page=3)

## Continuous-time models and likelihood scope

Matsen and Ralph give a full-sequence continuous-time process with local substitution rules. Their rule replacing $\ell a r$ by $\ell b r$ specializes to a family of sixteen instantaneous $4\times4$ central-base generators. A substitution changes the contexts of the adjacent sites for later events. Their equation (2) uses the matrix exponential on the full sequence state space, and §§6.1 and 10.2 give pruning with sequence states. This preserves the tree factorization conditional on ancestral sequences. The state space has size $4^L$ for a length-$L$ sequence. Their practical calculation for long sequences bounds the error from truncating the flanking regions. [Matsen and Ralph (2022), §§2, 6.1, 10.1–10.2](https://doi.org/10.1089/cmb.2021.0644)

Two earlier approaches use other dependence assumptions. Schöniger and von Haeseler model correlations within nonoverlapping pairs. Siepel and Haussler handle overlapping tuples by imposing a Markov assumption on successive *observed alignment columns* and computing conditional probabilities by tuple pruning. Their likelihood is exact for that model. It uses a different factorization from the whole-sequence process. [Schöniger and von Haeseler (1994)](https://doi.org/10.1006/mpev.1994.1026) · [Siepel and Haussler (2004), pp. 472–473, equations (4)–(5)](https://doi.org/10.1093/molbev/msh039)

The discrete model realizes the proposed extension directly. The continuous-time model also permits neighboring bases to evolve during an edge. These constructions answer the model extension. Efficient exact likelihood for arbitrarily long alignments and new topology invariants are separate problems.

The repository catalogue, archived outcome ledger and open and closed PRs were searched through 2026-12-02. The closest PR by topic, #787, addresses a different question about indels and inversions. Mathematical credit belongs to the cited authors. OpenAI Codex checked the formulations and drafted the scope note for the Formal Phylogenetics catalogue. [Prior PR #787](https://github.com/vltanh/phylogenetics-open-questions/pull/787)
