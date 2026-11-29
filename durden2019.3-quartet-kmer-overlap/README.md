# Positive-interior ambiguity of two-mer quartet distances

**Question:** `durden2019.3`, four-taxon topology identifiability from one fixed k-mer distance under the Jukes-Cantor/coalescent model.

**Result:** for **k = 2**, the positive-parameter images of splits `12|34` and `14|23` overlap on a nonempty open subset of the full six-dimensional observation space. An open set of source parameters has competitors on the other topology. Every edge has strictly positive finite length, and each population parameter is positive. The population is unknown and may differ between competitors.

This establishes generic nonidentifiability in the two-mer case. The catalogue question for all `k >= 2` remains **partial**, because this package does not claim the cases `k >= 3`. It concerns six expected squared Euclidean k-mer distances, not the full sequence or count-vector distribution. The published continuous-time expectation formula is the interface to the stochastic model.

## Deliverables

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Main Lean statements](lean/QuartetKmer/Main.lean), [exact certificates](lean/QuartetKmer/Certificates.lean), [derivatives](lean/QuartetKmer/Derivatives.lean), and [inverse-function overlap proof](lean/QuartetKmer/LocalOverlap.lean).
- [Canonical theorem-free definitions](lean/QuartetKmer/Defs.lean).
- [Palomar package](lean/palomar/QuartetKmer/): independent Challenge, Solution, comparator configuration, and v0.4 metadata.
- [Independent exact checks](checks/verify.py), [verification record](checks/VERIFICATION.md), and [unclaimed all-k continuation](docs/continuation.md).

## Verification status

**Source-reviewed draft; Lean compilation and comparator execution were not run.** Two agents independently checked the local-overlap argument and the rational derivative calculations. The exact SymPy checker passed the common-star equality, all 72 Jacobian entries, four matrix-inverse products, both direction products, and strict positivity. A source scan found no proof placeholders or custom axioms in proof/Solution modules. Deliberate placeholders occur only in the Challenge.

The package is arranged for Palomar submission and includes pinned dependencies. It has not been submitted, kernel-accepted, or externally mathematically reviewed. `checks/VERIFICATION.md` separates checks actually run from commands awaiting execution.

## Reproduce

From the repository root:

```sh
python durden2019.3-quartet-kmer-overlap/checks/verify.py
tectonic durden2019.3-quartet-kmer-overlap/docs/paper.tex --outdir durden2019.3-quartet-kmer-overlap/docs
```

Future Lean/kernel replay, not performed in this work:

```sh
cd durden2019.3-quartet-kmer-overlap/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Use `palomar/QuartetKmer/comparator.json` with the normal sandboxed comparator. The Challenge imports only theorem-free model definitions; the Solution imports the proof library.

## Paper-to-Lean map

| Paper | Lean |
| --- | --- |
| Theorem 1, open observation overlap | `two_mer_open_overlap` |
| Theorem 1, open ambiguous parameter set | `two_mer_open_parameter_ambiguity` |
| Lemma 2, local overlap criterion | `exists_open_overlap_of_inward_direction` |
| Lemma 3, matrix/inward certificate | `inverse12_right`, `inverse12_left`, `inverse14_right`, `inverse14_left`, `inward12_certificate`, `inward14_certificate` |
| Corollary 4, expected-distance collisions | `two_mer_distance_collision`, `normalized_distance_eq_iff` |
| Derivative calculations | `chart12_hasStrictFDerivAt`, `chart14_hasStrictFDerivAt` |

## Source and novelty boundary

Durden and Sullivant (2019), [DOI](https://doi.org/10.1007/s11538-018-0399-1), [preprint](https://arxiv.org/abs/1705.06993), Corollary 2.3 and Section 4. The intended new claim is the open positive-interior two-mer ambiguity, not the source probability formula or the inverse function theorem. Targeted searches found no later resolution of this precise instance; an exhaustive priority check is outstanding.
