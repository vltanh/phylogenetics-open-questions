# Verification record

The original paper's Theorem 2.4 and final question were checked in the full text. Byrka, Guillemot and Jansson's Corollary 3 supplies deterministic NP-hardness for complete unit rooted triplets. The single-outgroup reduction of Chatziafratis and Makarychev, Appendix C, uses an incomplete quartet profile. Lin's 2026 preprint gives a subexponential algorithm in total error budget and discusses conditional lower bounds. Repository and primary-literature searches for the quadratic promise, padding and promised hardness found no earlier proof of the stated threshold.

Jiang, Kearney and Li's published problem list, §3, Open Problem 3 (2000, p.199), asks about multiplicative approximation of complete MQI. Its question is related to Wu et al.'s exact promise question. Our additive hardness does not settle the multiplicative question.

| Original taxa | Padding leaves | Rooted input profiles | All full trees per profile | Tree–profile comparisons |
|---|---:|---:|---:|---:|
| 4 | 2 | 81 | 105 | 8,505 |
| 4 | 3 | 81 | 945 | 76,545 |
| 5 | 2 | 25 | 945 | 23,625 |

Full trees were enumerated independently of the scaffold. Topologies were decoded from tree path distances. The verifier establishes the exact formula, dominance of each candidate's best regraft, equality conditions for all optima, and integer quotient when the number of copies exceeds the pure-original range. The last suite tests canonicality with a smaller padding block. Independent review covered the reduction, the explicit-error promise, the additive decoding and the ETH extension.

The PDF builds and the Palomar metadata, static Lean source requirements, schema and shared Challenge definitions pass. Eleven uncompiled Lean bodies cover the rooted-to-quartet mismatch, sums of section costs, canonical graft inequality and equality, lexicographic separation, quotient and decision decoding, one- and two-sided additive gaps and the finite cost bound. The tree specialization, reduction complexity and ETH asymptotics are manuscript proofs with executable checks of the finite construction. No kernel replay, registration or external peer review has been completed.
