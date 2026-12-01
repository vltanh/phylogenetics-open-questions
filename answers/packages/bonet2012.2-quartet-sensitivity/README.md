# Quartet enumeration and single-four-set sensitivity

**bonet2012.2 — Literature, with a Claimed extension.** SIESTA records every optimal clade decomposition and counts the resulting trees. Taking the full clade set in the quartet-score dynamic program enumerates all global maximum-consistency trees. For compatible inputs this gives precisely the solution set in Bonet, Linz and St. John, Section 4, p. 284. Polynomial delay including termination would contradict their Corollary 3.4 unless P = NP. See the [manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).

The extension computes three conditional optimum scores and their exact multiplicities for each specified four-set. After the table is built, replacing the three local weights requires a constant number of arithmetic operations to find the new global score and decide uniqueness. Counts include trees that were initially suboptimal. The full table uses exponential preprocessing in the number of taxa.

## Reproduce the calculation

Run `python3 checks/verify.py`. The independent checker generates trees by leaf insertion and tests quartet display by edge splits. It compared every returned topology, best score, and multiplicity, every resolution on every four-set, and the effect of signed perturbations for 4–7 taxa. Each size used four profiles (empty, compatible, fully tied, and signed). This covered all 3, 15, 105, and 945 binary topologies at the four respective sizes. `checks/quartets.py` contains the memoized dynamic program. Its outgroup is the last taxon.

## Lean draft and source bridge

| Manuscript | Declaration in QuartetSensitivity | Representation |
|---|---|---|
| Fixed-outgroup encoding | generation | Natural-number leaf labels, canonical child order, exact clade generation |
| Lemma 1 | marking_forks | Clade separation for display, incident-component occupancy for marks |
| Published enumeration | enumerate_optima | Tie-preserving backtracking, every global maximizer once |
| Lemma 2 | forced_optimum | Inside/outside products compared with explicit forced trees |
| Theorem 3 | conditional_optimum | Doubled conditional score and multiplicity |
| Corollary 4 | update_four | Three alternative resolutions on the same four labels |

Each of the six library theorems has an explicit unfinished proof. The six Challenge placeholders restate the targets. The time bound, root-edge isomorphism argument, and complexity-theoretic corollary are paper arguments. Tectonic generated the three-page PDF. The package source and metadata were inspected statically. Lean elaboration, the kernel axiom audit, Comparator and Palomar preflight are deferred.

The standalone source archive contains the Lake project at its root, its pinned dependency manifest, the paper, executable checks, metadata, Challenge, Solution and license. The theorem namespace used by Comparator is QuartetSensitivityChallenge. Run `lake build` from its extracted root to begin proof development.

## Attribution and overlap

Bonet, Linz and St. John posed the enumeration question and proved the uniqueness hardness result. Bryant and Steel and the ASTRAL authors developed quartet optimization. Vachaspati and Warnow published the all-optima construction. The Formal Phylogenetics project supplied the question catalogue. An OpenAI Codex agent developed the single-four-set extension, implementation, draft and Lean statements. Independent mathematical review is pending. [Earlier PR 199](https://github.com/vltanh/phylogenetics-open-questions/pull/199) addresses bonet2012.1 with a near-common-taxon parameter, a different input guarantee and objective.
