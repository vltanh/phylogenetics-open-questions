# Candidate asymptotic application — not a completed theorem

**Status: Partial research checkpoint.** The paper and submitted Lean targets establish the finite rigid-core criterion, its distinct-edge decoration class, exact configuration bijections/counts, and finite probability/orbit identities. This note records the proposed application to the catalogue's almost-all question. The full network-ensemble application is **not** a submitted or claimed completed Lean theorem.

## Intended statement

Fix a leaf-label set $X$, with ℓ=|X| at least three. Let $\mathcal N_{X,r}$ be the isomorphism classes of binary phylogenetic networks on $X$ with reticulation number $r$. The intended conclusion is that, under the uniform law on this finite set, every pair of distinct leaf cards reconstructs the network and no one card does, with probability tending to one as $r$ tends to infinity. This would strengthen the requested upper bound to reconstruction number exactly two.

The limit must be specified. Uniformity on the infinite collection of all networks on a fixed leaf set is not a probability distribution. Binary networks here have $q=\ell+2r-2$ internal vertices; their prospective cubic generator has $m=q-\ell=2r-2$ vertices.

## Established finite ingredients

The source proves that a simple rigid common core and two distinct missing-leaf insertion edges force a unique common reconstruction, even among simple competitors of another vertex count or with a retained degree-four parent. It constructs actual isomorphisms and raw leaf cards; reconstruction or chart existence is not assumed.

Distinct-edge decorations of a simple asymmetric graph have rigid decorated subcores. Consequently every pair of leaf cards has the finite uniqueness property. A spare base edge supplies a different simple completion of each single card, with the same vertex set. For a three-connected cubic base, the decorations are binary phylogenetic networks: subdivision preserves the bridgeless core, and its unique blob contracts to the star on $X$. The submitted formal graph model does not yet define this blob-contraction network predicate, so that last interpretation remains a prose step.

## Exact configuration decomposition

Give each internal vertex three distinguishable stubs and each labelled leaf one stub, then choose a perfect matching. Let $E$ be the event that leaves have distinct internal parents and no matched pair joins parent stubs, including two stubs at the same parent.

On $E$, delete every leaf and suppress its parent. The source constructs a bijection to:

1. an injection from leaf labels to parent vertices;
2. a choice of one of the three pendant stubs at each parent;
3. a pairing on the remaining cubic vertices;
4. distinct oriented marked edges of that pairing.

Writing $M=3m/2$ and $(a)_b$ for a descending factorial, the count is

$$
|E|=(q)_{ℓ}\,3^{ℓ}\,2^{ℓ}\,(M)_{ℓ}\,(3m-1)!!.
$$

The submitted count proves all parent, stub, and marking factors. Its last factor is literally the cardinality of the reduced pairing type; substituting the elementary double-factorial pairing count is not a submitted target. For fixed ℓ the displayed ratio to $(3q+\ell-1)!!$ is $1-O_\ell(q^{-1})$. This asymptotic simplification is also outside the submitted finite endpoints.

Conditional on $E$, each reduced pairing has exactly the same number of original preimages. Uniformity is therefore a consequence of an actual constant-fibre bijection, not an assumed law for a chosen generator model. The graph surgery module relates the paired-stub incidence graph to literal edge decoration.

## Simplicity and generator properties

Let $S$ denote simplicity of the original graph and $S_0$ simplicity of the reduced cubic graph. On $E$, $S_0$ implies $S$. If $S$ holds but $S_0$ fails, at least one marked reduced edge belongs to a loop or parallel-edge defect. A uniform selection of ℓ distinct marks hits a defect set $D$ with probability at most ℓ|D|/M; the finite marking estimate is included in the source.

The expected number of defect edges of a cubic configuration is bounded independently of $m$: a prescribed stub pair has probability $1/(3m-1)$, and two prescribed disjoint pairs have probability $1/((3m-1)(3m-3))$. There are $O(m)$ loop choices and $O(m^2)$ parallel-pair choices. Thus the intended error bound is

$$
\Pr(E\cap S\cap S_0^c)=O_{ℓ}(m^{-1}).
$$

Together with the cubic simplicity limit $e^{-2}$, this would give $\Pr(E\cap S_0\mid S)\to1$. Conditional on $E\cap S_0$, the reduced graph is uniform simple cubic, hence asymptotically three-connected and asymmetric. The classical sources are listed below. The actual graph-event inclusion is now proved in `ConfigurationGraph.lean`. The cubic-defect expectation and conditioning limits have not been assembled into a submitted asymptotic source theorem.

## Why uniform isomorphism classes require another step

Asymmetry with probability tending to one does not by itself justify changing from labelled objects to uniform isomorphism classes. For a finite group action, the submitted source proves

$$
\Pr_{\Omega/\Gamma}(B/\Gamma)
=\frac{\mathbb E_\Omega[|\Gamma_\omega|\mathbf1_B]}
{\mathbb E_\Omega[|\Gamma_\omega|]}
\leq \Pr_\Omega(B)+\mathbb E_\Omega[|\Gamma_\omega|-1].
$$

The intended action permutes the internal labels while fixing $X$. McKay and Wormald's expected-automorphism bound applies to the degree sequence with a fixed number of degree-one vertices and all other vertices degree three. Its leaf-fixing subgroup has no larger excess. If the labelled network event has probability tending to one, conditioning preserves the expected-excess bound.

The actual internal/stub relabelling action on our configuration representation, its stabilizer identification with leaf-fixing graph automorphisms, and its quotient identification with the precise phylogenetic-network class have not been supplied as source theorems. The generic orbit identity is therefore not advertised as a formal proof of the uniform-network statement.

## Exact remaining work

- Define the connected phylogenetic-network class, including the original blob-contraction condition, in the same graph representation; prove that cubic three-connected decorations belong to it.
- Formalize the labelled-simple-graph and configuration conditioning bridge, using the now-proved defect-event inclusion and completing the quantitative error estimates. The established classical random-graph results can remain precisely identified literature inputs.
- Construct the relevant finite relabelling action and prove its orbit and stabilizer identifications. Do not assume a theorem saying that almost all labelled networks already satisfy the reconstruction criterion.
- Assemble the resulting limit theorem for the exact uniform isomorphism-class ensemble and review its applicability to all sufficiently large reticulation numbers.

These are the reasons the question-level status is **Partial** despite the complete finite reconstruction criterion. No claim that the original almost-all problem has been settled should be made from this package.

## Additional collision observation

When the two missing leaves use the same edge of a rigid simple core, the local edge classification gives three binary candidates: the two orders along that edge and the cherry at its subdivision vertex. Direct attachment adds a fourth size-free candidate with a common degree-four parent. The fourth has one fewer vertex, so it is excluded by the original fixed-vertex-count reconstruction definition. A concrete asymmetric cubic example checks all four isomorphism classes in `checks/verify.py`. The universal four-class nonisomorphism statement is not a separate submitted Lean endpoint.

## Primary sources

- L. van Iersel and V. Moulton, *Leaf-Reconstructibility of Phylogenetic Networks*, SIAM J. Discrete Math. 32 (2018), 2047–2066. [DOI](https://doi.org/10.1137/17M1111930), [accepted manuscript](https://ueaeprints.uea.ac.uk/id/eprint/67326/1/leaf_reconstructible_SIDMA.pdf).
- B. Bollobás, *A Probabilistic Proof of an Asymptotic Formula for the Number of Labelled Regular Graphs*, European J. Combin. 1 (1980), 311–316. [DOI](https://doi.org/10.1016/S0195-6698(80)80030-8).
- N. C. Wormald, *The asymptotic connectivity of labelled regular graphs*, J. Combin. Theory B 31 (1981), 156–167. [DOI](https://doi.org/10.1016/S0095-8956(81)80021-4).
- B. D. McKay and N. C. Wormald, *Automorphisms of random graphs with specified vertices*, Combinatorica 4 (1984), 325–338, especially Corollary 3.7. [DOI](https://doi.org/10.1007/BF02579144), [author-hosted scan](https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf). The published title says “specified vertices”; it is retained exactly.
