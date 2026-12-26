# Source audit and claim boundaries

## Original question

**Dan Gusfield, _Efficient methods for multiple sequence alignment with guaranteed error bounds_, Bulletin of Mathematical Biology 55 (1993), 141–154.**

- [Journal DOI](https://doi.org/10.1007/BF02460299)
- [Author preprint](https://csiflabs.cs.ucdavis.edu/~gusfield/multmaster.pdf), dated July 1991

The paragraph immediately following Theorems 4.1–4.2 in the author preprint asks for an input-dependent improvement to the evolutionary-tree MST guarantee. The objective optimizes both ancestral labels and topology. The package answers that computational direction with a distance-matrix certificate, strengthens it with supplied cuts, and characterizes the sharp dependence on `k`, `M`, and `D`. The metric assumptions and the separate sum-of-pairs objective are kept distinct.

## Later fixed-topology work

**Dan Gusfield and Lusheng Wang, _New uses for uniform lifted alignments_, Mathematical Support for Molecular Biology, DIMACS Series 47 (1999), 33–52.**

- [Author manuscript](https://csiflabs.cs.ucdavis.edu/~gusfield/uniform.pdf)

Section 1 defines the problem with a given rooted tree. The later lower-bound discussion includes an LP attributed to R. Ravi: edge variables on that topology must cover each terminal-pair distance along its prescribed path. This is relevant prior instance-specific lower-bound work. Its specified-topology optimization domain differs from the unrestricted topology used here; the package does not present it as a solution of the same formal problem or omit it from the literature boundary.

## Established Steiner-tree and optimization machinery

**Stefan Hougardy, Jannik Silvanus, and Jens Vygen, _Dijkstra meets Steiner: a fast exact goal-oriented Steiner tree algorithm_, arXiv:1406.0492v3 (2015).**

- [Primary manuscript](https://arxiv.org/abs/1406.0492v3)

Section 3, especially the 1-tree and tour bounds, explicitly uses doubled-tree traversal and metric shortcutting to derive Steiner lower bounds. These are established techniques. The present package makes no priority claim for inventing general tour-based or MST-based Steiner certification.

**Martin Grötschel, László Lovász, and Alexander Schrijver, _The ellipsoid method and its consequences in combinatorial optimization_, Combinatorica 1 (1981), 169–197.**

- [DOI](https://doi.org/10.1007/BF02579273)
- [Author-hosted paper](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1981a.pdf)
- [Institutional bibliographic record](https://ir.cwi.nl/pub/10046)

The paper's polynomial-time claim for rational LP optimization with a polynomial separation oracle uses this established framework. Here a violated spanning-tree inequality is found by an MST computation. The cut family is explicitly supplied and finite; the argument does not assume an oracle that enumerates all terminal cuts.

## What is established here

The package supplies a constructive proof of `(M+D)/2`, its exact dependence on the available statistics, a residual-cut extension valid without a residual triangle inequality, and actual insertion/deletion string extremizers. It also supplies exact rational certificate computation and complete uncompiled Lean drafts of the numbered mathematical results.

The original question is addressed in the intended direction of an efficiently computable guarantee. The claims are restricted to the stated model and do not establish a new best approximation ratio for every input. The source search is bounded; no exhaustive publication-priority certification is claimed.

## Distinctions preserved throughout

1. **Abstract versus string realizability.** A terminal distance matrix can be additive without having a realizing ancestral-string tree of the same weight. Exactness for strings requires an actual realizing tree.
2. **Metric versus residual weights.** Only the original distance must satisfy the triangle inequality. Cut domination ensures nonnegative terminal residuals; shortcutting is never performed with those residuals.
3. **Alphabet and edit costs.** The explicit sharp string family uses `m+2` symbols and insertion/deletion cost one, hence substitution cost two. No arbitrary-size fixed-alphabet sharpness claim is made.
4. **Set versus occurrences.** Zero-length homopolymers can coincide. Their terminal set shrinks, while the computed `M`, `D`, and optimum remain unchanged.
5. **Mathematics versus executable verification.** The library is a reviewed proof draft. No Lean build, kernel check, Comparator acceptance, or formal proof of the Python/LP running time is claimed.
