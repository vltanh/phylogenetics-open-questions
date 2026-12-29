# Proof and verification scope

Goh, Fuchs and Zhang's Definition 1 counts proper ancestor and leaf incidences by internal vertex. Counting them by leaf gives the sum of depths in edges. Equations (4) and (5) give the total for equally weighted unordered shapes, with an extra term at even leaf counts. Theorem 2 gives the asymptotic mean over shapes. [Source, Section 3](https://doi.org/10.1007/s00285-022-01831-2)

Billey, Konvalinka and Matsen's Theorem 2 gives the unweighted shape count as a sum over binary partitions. Gessel's Theorem 6.1 gives coefficients for arbitrary powers of the complement of the shape series after specialization of the cycle index. The marked-leaf expansion allows distinct exponents at different dyadic levels. [Unweighted shape count](https://doi.org/10.1016/j.jcta.2016.10.003) · [Cycle-index coefficients](https://doi.org/10.1016/j.jcta.2021.105498)

| Lean declaration | Scope |
|---|---|
| `canonical_idempotent`, `height_enumeration`, `shapes_exact` | The finite height recursion gives exactly the canonical shapes of the required leaf count. |
| `leaves_positive`, `height_lt_leaves`, `depth_support` | Shape height bounds the support of the depth histogram and is strictly below its leaf count. |
| `leaf_histogram_count`, `leaf_histogram_moment`, `total_from_profile` | The histogram counts each leaf occurrence, its first moment is the Sackin index, and aggregating over shapes commutes with the first moment. |
| `parameter_step` | The explicit weighted sum defining the exponent satisfies the recurrence from the dyadic expansion. |

The manuscript proves the unordered-pair profile generating equation, the full coefficient expansion and the binary-partition formulas. The checker compares the formulas against the parity-sensitive published recurrence and against direct shape and depth enumeration.
