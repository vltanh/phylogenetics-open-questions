# Source bridge and verification

| Result | Lean target in CollessCore | Representation |
|---|---|---|
| Positive count and zero-offset count | positive_formula, perfect_count | ShapeAt fixes the leaf count and restricts all internal tags to zero. Minimizer compares the Colless score with every such canonical shape. RankedCore enforces admissible splits, strict ancestor levels, canonical child order and surjectivity onto occupied levels. |
| Reflection | reflection | The two arguments have complementary mark counts in the same interval. |
| Dyadic limit | ray_limit, representation, entropy_reflection, endpoints, positive_interior | entropy is the supremum of the monotone lower sequence. ray_limit identifies it with the uncorrected limit. Representation equality uses cross multiplication of the two dyadic fractions. |
| Balanced core | perfect_core | Perfect ignores internal level tags and requires equal height on every root-to-leaf path. The geometric slack bijection is proved in the text. |
| Compressed exact counts and certified intervals | compressed_count, entropy_interval | powerRow implements the row sum using integer binomial coefficients. The running-time estimate is a manuscript argument. |
| Sharp endpoint | endpoint_asymptotic, takagi_endpoint, score_profile_ratio | The finite Takagi sum uses integer remainders to compute distances to the nearest integer. |

The internal code pairs the branch level and the two child codes injectively. Sorting by that code at every fork gives one representative of the unordered shape by induction. An untagged leaf has code zero and all forks have positive codes. The positive counting theorem applies to canonical representatives with every node included in the definition of the Colless index. Ordered core assignments used in the entropy bound are divided by a bound on orbit size only in the lower estimate.

All 14 theorem bodies in Results.lean are explicit `sorry` proofs. The independent Challenge syntax repeats the target declarations with its own 14 intentional specification placeholders. Solution reuses the corresponding implementation declarations. The proofs of the theorem statements, the canonical-representation bijection and the slack correspondence have not been accepted by Lean. The manuscript gives mathematical arguments. No kernel, build, Comparator, axiom check or registry submission ran.

The following checks ran on the supplied sources on December 1, 2026.

- Tectonic generated the four-page PDF. The PDF text and displayed formulas were inspected against the source.
- The Python checker optimized over all 19,767 unordered shapes through 16 leaves and compared with an independent all-root-split recurrence. It tested 63 instances of the positive coefficient formula, 54 compressed counts and 330 slack lower bounds. It checked the equal-split bound through 384 leaves and positive seeds for every nonpower size through 192.
- The Palomar metadata loader and static Lean module-source inspector ran. All 14 Challenge, Solution and implementation target signatures matched. Static source checks do not elaborate terms.

Fischer, Herbst, Kersting, Kühn and Wicke posed the catalogue count questions. Coronado, Fischer, Herbst, Rosselló and Wicke established the minimizer recurrence and formulated the broader graph question. The earlier Formal Phylogenetics manuscript supplies the polynomial count and marked-slot correspondence. The new work is the positive interpretation of its coefficients, the dyadic entropy, its endpoint law and the certified computation. The-Anh Vu-Le is the responsible project maintainer. OpenAI Codex drafted the mathematics, manuscript, Lean statements and executable checks. This document records author-side checks.
