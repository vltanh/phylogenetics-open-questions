# Exact streaming software: proof and boundaries

`checks/sequential.py` accepts unambiguous binary alignments. It does not infer alignments, fill gaps, or recode nucleotides. A fixed collection of `Q` quartets is processed using disjoint consecutive site pairs with a common iid CFN law.

## Adaptive factor

From the previous counts, add one to each of the three outcomes, forming `p,m,z`. If `p <= m`, choose `(1,1,1)`. Otherwise multiply `p,m` by

```
r = min(1, 1 / (2*(p + 3*m))).
```

The scaled law lies in the correct-split triangle; the two oracle formulas therefore give a feasible factor. Each factor is chosen before consuming the next outcome. Fractions and direct inequalities are checked exactly. The numbered mathematical guarantee applies to every rule choosing admissible factors, while the implementation is tested code and not a Lean refinement.

## Uniform sign mixture

For active outcome counts `P,M` and `K=P+M`, define

```
S(P,M) = integral_0^1 (1+l)^P * (1-l)^M dl
       = A / ((M+1)*B),
A = sum_{j=0}^P binomial(K+1,j),
B = binomial(K+1,P).
```

One derivation of the closed form is to change variables to `t=(1+l)/2`. The integral becomes `2^(K+1)` times the beta-polynomial tail from `1/2` to `1`. Its antiderivative is the binomial tail: differentiation of `sum_{j=0}^P binomial(K+1,j)*t^j*(1-t)^(K+1-j)` telescopes to `-(K+1)*binomial(K,P)*t^P*(1-t)^M`. Evaluation at the endpoints gives the displayed formula.

The updates follow directly from Pascal's rule:

- After `+`: `A' = 2*A + B*(M+1)/(P+1)`, `B' = B*(K+2)/(P+1)`.
- After `-`: `A' = 2*A - B`, `B' = B*(K+2)/(M+2)`.
- After `0`: the two active counts and `A,B` do not change.

Every division in the integer recurrences is exact and checked. The returned evidence is `(adaptive + S)/2`; it starts at one. A mixture of nonnegative valid capital processes is valid. This mixture argument and integral identity are supplementary mathematics; they are not in the Lean formal core.

## Certification

For each quartet and each ordered pair of resolutions, maintain the running maximum of evidence. A resolution is certified after its two directed comparisons both reach `2*Q/alpha`. A wrong certificate entails a crossing against the true resolution. There are `2*Q` such comparisons, so a union bound controls the probability of any wrong certificate by `alpha`. Dependence among quartets does not invalidate the union bound. Multiple incompatible certificates produce an empty local confidence set and are never silently reconciled.

The tool outputs local quartet confidence sets, which are an implicit representation of tree constraints. It does not claim a polynomial global quartet-compatibility solver.

## Complexity and checks

Each comparison stores three counts, two binomial integers, capital, and its maximum. Each site pair requires a constant number of arbitrary-precision arithmetic operations per comparison. Bit lengths and arithmetic cost grow with the stream; constant bit complexity is not asserted.

`verify.py` checks the binomial formula against direct exact integration of the expanded polynomial for every `P+M <= 14`, checks recurrence paths in shuffled order, verifies projected factors for every count table of total size at most 20, and computes exact stopping probabilities for selected null laws through horizon 7. These calculations supplement the hand proofs; they do not establish a universal software-correctness theorem.
