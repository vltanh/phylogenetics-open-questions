# Arbitrary substitution, deletion and insertion composition

This draft answers [rivas2008.2](../../../questions/rivas2008.2.json). Rivas and Eddy asked to allow any finite substitution generator, different deletion rates by residue, and an arbitrary distribution of freshly inserted residues.

The [paper](docs/paper.pdf) constructs a normalized endpoint kernel and proves exactly when it composes along time intervals. For arbitrary rates it gives a continuous-time sequence process with the same instantaneous edit rates, finite equations for tagged branch likelihoods, and a certified finite approximation to ordered alignment likelihoods on a rooted tree. The tree computation chooses a specific order between independent insertions. Its finite enumeration can be expensive.

## Verify

Run `python3 checks/verify.py` from this directory. It compares the finite substring equations against the direct word generator using exact rational coefficients. It also checks the explicit semigroup counterexample and a pure-birth tail. The current output is in [results.json](checks/results.json).

The Lean source defines the augmented endpoint kernel, uniformized edit histories on words and trees, tagged family equations, and the explicit finite error certificate. The ten theorem bodies remain open as listed in [FORMALIZATION.md](docs/FORMALIZATION.md). The standalone Palomar project pins Lean, mathlib and transitive dependencies. Lean and Comparator compilation are deferred.

## Credit

Elena Rivas and Sean R. Eddy posed the question. Thorne, Kishino and Felsenstein introduced the immortal-link model, and Miklós, Lunter and Holmes provide the general rate-grammar setting. Holmes identified the original sequence consistency problem. The earlier repository draft sketched ordered multitype families and proved a distinct normalization obstruction. The-Anh Vu-Le directed the research with OpenAI Codex assistance. [Original question](https://doi.org/10.1371/journal.pcbi.1000172) [Earlier draft](https://github.com/vltanh/phylogenetics-open-questions/pull/256)
