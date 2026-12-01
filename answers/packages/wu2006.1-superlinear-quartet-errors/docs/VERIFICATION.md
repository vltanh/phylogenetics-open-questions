# Verification record

The original paper's Theorem 2.4 and final question were checked in the full text. Byrka, Guillemot and Jansson's Corollary 3 supplies deterministic NP-hardness for complete unit rooted triplets. The single-outgroup reduction of Chatziafratis and Makarychev, Appendix C, uses an incomplete quartet profile. Lin's 2026 preprint gives a subexponential algorithm in total error budget and discusses conditional lower bounds. Repository and primary-literature searches for the quadratic promise, padding and promised hardness found no earlier proof of the stated threshold.

Jiang, Kearney and Li's published problem list, §3, Open Problem 3 (2000, p.199), asks about multiplicative approximation of complete MQI. Its question is related to Wu et al.'s exact promise question. Our additive hardness does not settle the multiplicative question.

| Original taxa | Padding leaves | Rooted input profiles | All full trees per profile | Tree–profile comparisons |
|---|---:|---:|---:|---:|
| 4 | 2 | 81 | 105 | 8,505 |
| 4 | 3 | 81 | 945 | 76,545 |
| 5 | 2 | 25 | 945 | 23,625 |

Full trees were enumerated independently of the scaffold. Topologies were decoded from tree path distances. The verifier establishes the exact formula, dominance of each candidate's best regraft, equality conditions for all optima, and integer quotient when the number of copies exceeds the pure-original range. The last suite tests canonicality with a smaller padding block. Independent review covered the reduction, the explicit-error promise, the additive decoding and the ETH extension.

## Executed formal verification

Root batch 3688 passes the full pinned build and all **11 original targets**. The exhaustive import-all audit checks **113 public/private/generated declarations**. Actual con-ron verifies **6899 declarations**; NanoDa and Lean also accept. Only `propext`, `Classical.choice` and `Quot.sound` occur. All original Lean files, models, theorem types, proof bodies, pins and Comparator targets are byte-identical.

Lean verifies the original rooted/outgroup-resolution mismatch equivalence, section-sum lower bound/equality, canonical graft cost and optimality comparisons, lexicographic separation, quotient/decision decoding, additive-gap arithmetic and finite supplied-witness bound. Literal tree restriction/regrafting, complete-table generation, polynomial many-one/NP arguments and ETH asymptotics remain manuscript proofs and executable finite constructions.

Own unpublished complete negative answer under P!=NP to the quadratic-error extension, with every fixed superlinear-power promise; Claimed, no verified complete Literature resolution. [Measured receipt](../checks/root-verification.json) · [Source and proof-route report](AUDIT.md).
