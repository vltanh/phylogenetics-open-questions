# Exact quintet substitution for serial 2-cycles in level-1 networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](RESEARCH.md) · [Verification](VERIFICATION.md)

**Partial answer to [cummings2026.1](QUESTION.json).** Consider a chain of parallel hybrid edges and ordinary intervals on a fixed stem, with no side attachments. Under independent inheritance, two chains produce the same unrooted quintet concordance factors in every surrounding network exactly when they have the same signature `(A,B,D,C)`. A known six-taxon caterpillar recovers the signature. On a known stem with at least four descendants the signature is recoverable if outside taxa give distinct continuation probabilities. Otherwise regular positive blocks have nearby alternatives with different signatures and the same observations.

## What a chain preserves

The entries `A,B,D` are survival probabilities for two, three and four singleton lineages. The last entry `C` is a shift. With four descendants and one outside taxon, the centered probability that the outside taxon is the middle leaf transforms by `q ↦ C + D q`. In backward time, combine a lower signature with an upper one by

```text
(A,B,D,C) * (a,b,d,c) = (Aa, Bb, Dd, C + Dc).
```

The transition on rooted forests with at most three entering lineages depends only on `A,B`. Those coordinates commute. Reversing a pair of cycles can nevertheless change the outside-middle probability by `4705859/206158430208` on the explicit quintet in Corollary 9.

An ordinary edge of survival `z` has signature `(z,z³,z⁶,0)`. A positive cycle can pass the rooted-triple test `B=A³`, but it cannot pass the universal quintet test. Two positive cycles separated by a positive ordinary edge can pass both. At a regular positive block consisting of a cycle with a freely varying adjacent upper interval, any prescribed number of additional cycles can be inserted while preserving every quintet marginal. Regularity holds on a dense open set. The construction changes the block parameters and fixes the surrounding chain.

## Exact calculator

List the factors from descendant to ancestor. Use rational strings for cycle inheritance and parental survivals, such as `{"g":"1/2","x":"9/10","y":"7/10"}`, or an ordinary survival such as `{"edge":"99/100"}`. Every input parameter must lie strictly between zero and one. The empty list represents the identity.

```sh
python3 -B checks/compress.py checks/example.json
python3 -B checks/verify.py
python3 -B checks/independent_audit.py
python3 -B checks/context.py
```

The top-level `D` gives four-lineage survival and `offset` gives `C`. The fields `kernel`, `edge_equivalent` and `half_inheritance_cycle_certificate` concern the rooted-triple problem. Within the certificate, `D` denotes the discriminant in Theorem 10. The field `quintet_edge_equivalent` tests the full signature. For the empty list the edge tests use survival one. The field `graft_observations` gives the probabilities of Theorem 16 in the order of that theorem.

## Scope

The [Lean project](lean/) proves the finite transition and observation identities, inverse and existence results. The [proof map](docs/FORMALIZATION.md) distinguishes those statements from the continuous-time derivation and general network interpretation. Global reconstruction from quintets in an unknown network and the full stochastic image with arbitrary inheritance remain open here.
