# Two endpoint tests for all single-character likelihood maximizers

**Verification:** The full Lean build, six-target standard-axiom audit, sandboxed Palomar comparator (including Lean and NanoDa), exact statement/dependency comparison, specification synchronization, and all 1,138 independent exact checks passed in [CI](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271987865/job/141374730658). Comparator judgement: `accepted`.

**Question:** `tuffley1997.1` (Tuffley and Steel, 1997, Section 7, p. 606).

**Result:** A complete characterization of every maximizing parameter vector for an arbitrary finite alphabet in the uniform random-cluster model, including all continua of maximizers. On trees, the published equivalence with the symmetric substitution model makes this a characterization in the original model. The new graph/model theorem is proved in Lean; the established model equivalence is cited background, with an explicit formalization boundary below.

## Main result

Use the per-target-state symmetric edge parameter `p_e` and normalize by
`q_e = r p_e`. Tuffley–Steel's original total-change parameter is
`p_TS,e = (r − 1) p_e`, so equivalently `q_e = r p_TS,e / (r − 1)`. Let:

- `D = {e : q_e = 1}` be the edges deleted with certainty;
- `A = {e : q_e > 0}` be the edges that can be deleted;
- `b(C)` count the connected components of the graph after deleting `C` that contain an observed vertex;
- `m` be the smallest `b(C)` among deletion sets whose components are monochromatic at the observations.

Then `q` maximizes the character likelihood **if and only if** deleting `D` gives monochromatic observed components and `b(A) = m`.

This uses two endpoint tests, not enumeration of all intermediate cuts. All maximizers form exactly the union of closed coordinate faces with compatible lower cut set `D` and optimal upper cut count `b(A)=m`. An exact deficit identity also gives a likelihood-loss certificate from any failing deletion pattern.

The proof covers arbitrary finite graphs for the independent uniform random-cluster model, arbitrary tree shapes, arbitrary numbers of observations, arbitrary finite alphabets with at least two states, degree-two vertices, internal observations, and the empty observation set. The graph generality does not turn this into a standard phylogenetic-network Markov-model theorem.

## Files and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and statement-to-code map.
- `lean/LikelihoodFaces/`: the concrete graph definitions and complete proof library.
- `lean/palomar/LikelihoodFaces/`: standalone Challenge, matching Solution, metadata, and comparator configuration.
- `lean/scripts/Audit.lean`: axiom checks on the submission theorems.
- `checks/certify.py`: exact rational tree certificate, using the classical unit-cost parsimony recurrence.
- `checks/verify.py`: independent exact checks of the implementation and model interpretation.

With Lean/Mathlib `v4.37.0-rc1` installed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LikelihoodFaces/comparator.json
```

The comparator requires Linux, `bubblewrap`, and an unprivileged user. It checks the
Challenge/Solution statement match, permitted axioms, and proof exports with Lean
and NanoDa. Keep its sandbox enabled.

Run the independent checks and a continuum example:

```sh
python checks/verify.py
python checks/certify.py checks/three_state_star.json
```

The checks cover 1,138 cases. They include all 729 three-state-star characters and boundary patterns, 405 exact comparisons of the Markov and random-cluster likelihood formulas and the parsimony/component optima, and four points of the Tuffley–Steel continuum. They are implementation checks, not a proof by enumeration.

Build the paper using a standard LaTeX installation:

```sh
pdflatex -output-directory=docs docs/paper.tex
pdflatex -output-directory=docs docs/paper.tex
```

## Precisely what is formalized

The Lean likelihood is defined by the standard independent-cut/uniform-component formula. Actual graph connectivity is generated from the supplied edge endpoints. Its restriction to observed vertices defines a quotient; the quotient cardinality counts observed components. Compatibility, component monotonicity, the likelihood maximum, the endpoint criterion, the complete union of faces, and the deficit certificate are proved from these definitions.

Two established background results are cited, not silently assumed as Lean axioms:

1. Casanellas and Steel (2017), published Proposition 2, identifies the random-cluster and equal-input Markov character distributions on trees.
2. Tuffley and Steel (1997), Theorem 1, gives the maximum `r^(-parsimony-1)`. Combined with the first background result and the new maximum theorem, this identifies `m = parsimony + 1` on trees with nonempty observations. For an empty observation set, `m = 0` and every parameter vector has likelihood one.

The entrywise normalization of the symmetric transition matrix is checked algebraically in Lean. A separate formal proof of the full Markov/random-cluster equivalence is not included. The Python parsimony implementation and its runtime are outside the formal proof boundary. No common-mechanism multisite, molecular-clock, bounded-parameter, nonuniform-frequency, or GTR extension is claimed.

The Solution and proof library contain no `sorry`, `admit`, or added axioms. The standalone Challenge contains intentional proof placeholders for its submission targets; the Solution supplies the same statements with proofs. The permitted foundational axioms are `propext`, `Quot.sound`, and `Classical.choice`.

## Sources and review status

- Tuffley, C.; Steel, M. (1997). *Links between maximum likelihood and maximum parsimony under a simple model of site substitution*. [DOI](https://doi.org/10.1007/BF02459467). [Author-hosted PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/links.pdf).
- Casanellas, M.; Steel, M. (2017). *Phylogenetic mixtures and linear invariants for equal input models*. [DOI](https://doi.org/10.1007/s00285-016-1055-8). [Published PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/mixtures.pdf).
- Fischer, M.; Thatte, B. (2010). *Revisiting an equivalence between maximum parsimony and maximum likelihood methods in phylogenetics*. [DOI](https://doi.org/10.1007/s11538-009-9446-2).

This is an AI-assisted research draft. Novelty and fidelity assessments are self-assessed and await independent expert review. The project is packaged for Palomar review; nothing has been submitted to Palomar by this change.
