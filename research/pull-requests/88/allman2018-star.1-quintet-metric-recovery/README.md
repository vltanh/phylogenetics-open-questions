# Recovering quintet species-tree lengths from USTAR metrics

This directory gives a five-taxon answer to question `allman2018-star.1`: the
population USTAR matrix determines the root and every finite, strictly positive
internal coalescent length of a binary species quintet. The explicit inverse
uses arithmetic, square roots and logarithms. A known rooted shape needs only
three selected split marginals. The general question for one larger-taxon
distance matrix remains open.

The [paper](docs/paper.pdf), [Lean proof draft](lean/UstarQuintet/Main.lean),
[independent checks](checks/verify.py), [decoder](checks/recover.py), and
[Palomar review archive](submission.zip) accompany the result.
**The Lean development is source-reviewed and uncompiled.** No Lean elaboration,
kernel check, Comparator run or axiom audit has been performed. The proof library
and Solution contain no admitted proofs or added axioms; the independent
Challenge has its 19 deliberate placeholders. See [verification](checks/VERIFICATION.md).

## Main statements

Let `D` count gene-tree graph edges, with each edge of an unrooted binary quintet
assigned length one. If `q_ab` is the marginal probability of the split `ab|cde`,
then

\[
q_{ab}=5-\tfrac12(D_{cd}+D_{ce}+D_{de}).
\]

This holds for every gene-tree law, for empirical averages, and even for signed
weights of total mass one. An entrywise error at most `ε` in `D` produces an error
at most `3ε/2` in each recovered marginal. The formula recovers split marginals,
not the joint distribution of all fifteen gene-tree topologies.

| Paper | Result | Main Lean declarations |
| --- | --- | --- |
| Theorem 1 | Affine split recovery, empirical-law bridge, and `3ε/2` error bound | `recover_ustar`, `ustar_injective`, `recover_weighted_gene_distances`, `recover_lipschitz` |
| Theorem 2 | Explicit inverse for each positive rooted shape and logarithmic length conversion | `caterpillar_inverse`, `balanced_inverse`, `pseudo_inverse`, `length_from_power` |
| Proposition 3 | Three specified split marginals identify each known rooted shape | `caterpillar_three_identifies`, `balanced_three_identifies`, `pseudo_three_identifies` |
| Proposition 4 | Seven roots have disjoint sign patterns, specializing published tests | `model_signature`, `signature_unique` |
| Theorem 5 | Full root and parameter identifiability on a fixed unrooted skeleton | `metric_identifiable` |
| Proposition 6 | Root-contrast distance errors at most `2ε`, `2ε`, `5ε` | `signal_distance_formulas`, `signal_distance_bounds` |
| Proposition 7 | Two literal six-taxon tree laws with equal distance averages and different split marginals | `witness_labels`, `six_taxon_equal_distances`, `six_taxon_different_splits` |

For three canonical rooted shapes, write `X=exp(-x)`, `Y=exp(-y)`, `Z=exp(-z)`.
The inverse algebra is valid throughout `(0,1)^3`, including parameter values
where generic identifiability alone would be insufficient. The selected
coordinates are `q_ab,q_ac,q_cd` for the caterpillar, `q_ab,q_ac,q_ad` for the
balanced shape, and `q_ab,q_ad,q_de` for the pseudocaterpillar. The caterpillar
reduction solves a strictly increasing cubic on `[0,1]`.

## Relation to the original question

The original [USTAR paper](https://doi.org/10.1109/TCBB.2016.2604812) explicitly
asks how the returned lengths relate to true species-tree lengths. Its
Theorem 4.2 supplies the unrooted topology from the population matrix. The
present proof then recovers the root and internal lengths. The full population
fitted metric, including its pendant edge lengths, retains the pairwise matrix;
retaining only fitted internal lengths is outside the claim.

The canonical probability maps are the published Table 2 of
[Allman, Degnan and Rhodes (2018)](https://doi.org/10.1007/s11538-017-0363-5).
The root comparisons are credited specializations of that paper. The middle
contrast is Proposition 5, expression (12), in the journal PDF; it is
Proposition 5.6, expression (10), in [arXiv:1704.04268](https://arxiv.org/abs/1704.04268).
Neither these maps nor the root tests are claimed as new. See
[selection and prior-art notes](docs/SELECTION.md).

Lean defines those explicit polynomial maps and proves their inverse identities,
positivity-based uniqueness, and root partition. The MSC derivation of the
published table and the theorem recovering the unrooted skeleton are external
literature dependencies, not custom axioms or assumptions of invertibility.
The six-taxon collision concerns arbitrary tree laws; it does not establish
MSC nonidentifiability at six taxa. A submatrix of a larger USTAR matrix is not
automatically the matrix obtained by pruning each gene tree to five taxa.

## Decoder and checks

`checks/recover.py` uses Python's standard library. Supply a JSON object with a
five-by-five `distance_matrix` and optional five-element `labels` list:

```sh
python checks/recover.py input.json --limit 3
python checks/verify.py
python checks/check_package.py
```

Use **graph-edge distances**. For an NJst convention counting internal nodes on
each leaf-to-leaf path, add one to every off-diagonal entry first. Preserve zero
diagonal entries. The decoder enumerates 15 skeletons and seven roots per
skeleton, computes admissible positive inverse candidates, and orders them by
the maximum distance residual. This is an algebraic candidate decoder, not a
least-squares optimizer or certified floating-point implementation.

Raw empirical averages recover their empirical split marginals exactly. A
metric fitted to a finite sample generally changes those averages; the stated
error bounds quantify this change but do not certify a root from approximately
zero contrasts. Positive root gaps and inverse denominators can be arbitrarily
small near parameter boundaries. No uniform finite-sample guarantee is claimed.

The independent checker reconstructs exact rational Kingman gene-tree laws and
literal graph distances; it does not merely call the inverse's forward map.
Recorded checks cover 15 quintets, 120 two-tree mixtures, 81 Kingman models,
65 symbolic identities, all 105 labelled rooted decoder inputs, and the
six-taxon witness. Symbolic checking requires SymPy; static metadata checks
require PyYAML and jsonschema. Results are in [RESULTS.json](checks/RESULTS.json).

## Palomar package and provenance

[PALOMAR.md](PALOMAR.md) describes the pinned project, independent Challenge and
Solution, Comparator configuration, exact statement alignment, and remaining
verification commands. The review archive includes this entire directory's
substantive files and a SHA-256 manifest. It is prepared for submission, not
submitted or represented as kernel-verified.

The-Anh Vu-Le directed the project. GPT-6 Astra Pro agents derived and reviewed
the new algebra, wrote the proof draft and manuscript, and implemented the
checks. No independent human review or original-author endorsement is claimed.
Licensed under Apache-2.0.
