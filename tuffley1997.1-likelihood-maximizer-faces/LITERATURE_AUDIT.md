# Literature audit — 29 November 2026

## Original question verified directly

Tuffley and Steel (1997), *Links between maximum likelihood and maximum parsimony under a simple model of site substitution*, DOI [10.1007/BF02459467](https://doi.org/10.1007/BF02459467), Section 7, p. 606, asks for a complete classification of all maximizing edge vectors for general state number. The scanned [author-hosted paper](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/links.pdf) was inspected directly. Section 5's three-state star establishes why noncorner continua must be included; the paper's Theorem 3 concerns two states.

## Relevant later work examined

- Casanellas and Steel (2017), *Phylogenetic mixtures and linear invariants for equal input models*, DOI [10.1007/s00285-016-1055-8](https://doi.org/10.1007/s00285-016-1055-8). The [published paper](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf), Section 2.3 and Proposition 2, explicitly defines the random-cluster representation and proves its equivalence to equal-input tree models. Its central results concern mixtures and invariants. Its multilinearity lemma is background, not a result claimed here as new.
- Fischer and Thatte (2010), *Revisiting an equivalence between maximum parsimony and maximum likelihood methods in phylogenetics*, DOI [10.1007/s11538-009-9446-2](https://doi.org/10.1007/s11538-009-9446-2), investigates bounded substitution probabilities and molecular-clock constraints. Its reported results warn against extending this unrestricted-cube criterion to those different domains.

## Search scope and novelty boundary

Targeted searches included combinations of Tuffley–Steel with “complete classification,” “maximizers,” “maximising,” “continuum,” and “faces,” plus primary sources on the random-cluster and equal-input representation. These searches did not locate an earlier all-alphabet characterization by the two extremal deletion sets, or the corresponding explicit union of maximizing coordinate faces.

This is a **novelty-unconfirmed result**, not an assertion that an exhaustive literature search proves priority. The original question and the model-equivalence provenance are verified; absence of an earlier solution is self-assessed. The package should receive independent phylogenetics review before priority, publication, or a catalogue's independently-settled status is asserted.

## Exact mathematical and formal scope

The new statements are proved for the concrete uniform random-cluster likelihood on an arbitrary finite graph. Tree-model interpretation uses the cited equivalence and the classical Tuffley–Steel maximum formula. Those background equivalences are explicitly outside the Lean proof boundary; no corresponding axiom is introduced. The Lean theorem is neither conditioned on the desired classification nor reduced to a pre-assumed abstract compatibility/count system.
