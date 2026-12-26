# Finite configuration probabilities

## Setup

Fix ℓ >= 3 named leaves and q internal degree-three vertices. The
uniform configuration model pairs all D = 3q+ℓ stubs. Here q-ℓ = m is
even with 3m/2 at least ℓ. Let E mean (i) the leaves meet *distinct* internal parent
vertices and (ii) no two remaining parent stubs are paired, including
two stubs at the same parent. Let S mean the original grouped-stub
graph is simple, and S0 that the cubic generator obtained by
suppressing every parent is simple. Conditional on E, the pairing bijection in `TwoCard/ConfigurationCount.lean`
identifies a uniform cubic pairing on m vertices and ℓ distinct,
uniformly oriented, marked edges.

## 1. Explicit probability that the regular-parent event fails

Write T = 3q+ℓ, and assume q > ℓ and T >= 6.
A union bound over the leaf-stub pairs gives

```
Pr(a leaf meets another leaf) <= choose(ℓ,2)/(T-1).
```

For two specified leaf stubs to meet *different* stubs of the same
internal vertex, choose the internal vertex (q choices) and an ordered
pair of its three stubs (3*2 choices). Both prescribed pairing events
have probability 1/((T-1)(T-3)). Therefore

```
Pr(two leaves meet the same internal parent)
    <= choose(ℓ,2)*6q/((T-1)(T-3)).
```

Condition on the event that all leaf mates are at distinct internal
parents, and condition further on the actual chosen leaf-parent stub
mates. There remain T-2ℓ=3q-ℓ uniformly paired stubs, of which
exactly 2ℓ are at parents. The probability that any two parent
stubs meet is at most choose(2ℓ,2)/(3q-ℓ-1). As the conditional
bound is independent of the specific assignment,

```
Pr(E^c) <= choose(ℓ,2)/(3q+ℓ-1)
         +choose(ℓ,2)*6q/((3q+ℓ-1)*(3q+ℓ-3))
         +choose(2ℓ,2)/(3q-ℓ-1).
```

Thus Pr(E^c)=O_ℓ(q^{-1}) for fixed ℓ.

## 2. Exact expected defect count of a cubic pairing

Let Q be uniformly paired on 3m distinguishable stubs, three at each
vertex, with m even and m>=2. Let L(Q) be the number of loop edges,
P(Q) the number of *unordered pairs of distinct parallel edges*, and
D(Q) the number of individual edges which are loops or occur in a
parallel bundle of multiplicity at least two. Plainly

```
D(Q) <= L(Q)+2 P(Q).
```

Each of the m times choose(3,2) = 3m possible within-vertex stub pairs
is matched with probability 1/(3m-1), giving

```
E[L] = 3m/(3m-1).
```

For P, choose two distinct vertices (choose(m,2)), choose two of
their three stubs each (3^2 choices), and one of the two perfect
pairings across those two chosen stub pairs (2 choices).
Both prescribed matches occur with probability
1/((3m-1)(3m-3)). Consequently

```
E[P] = 9m(m-1)/((3m-1)(3m-3)).
E[D] <= E[L]+2E[P] = 9m/(3m-1) < 4.
```

The last identity cancels 3m-3=3(m-1), valid since m>=2.

## 3. Marked defects and a sharper finite error bound

A uniformly marked ordered list of ℓ **distinct** edges of a
fixed cubic pairing (M=3m/2 edges) hits any fixed set D(Q) with
probability at most ℓ D(Q)/M. This is precisely the finite
marking union bound in
`TwoCard/Probability.lean`.

On E, if the original graph is simple but its cubic reduction is not,
some marked edge must be defective. An unmarked loop or unmarked
parallel pair would survive untouched in the original graph. A marked
loop itself may also make the original nonsimple. The implication to a
marked defect remains valid. The actual graph-event implication is
recorded in `TwoCard/ConfigurationGraph.lean`.

Conditional on E, the reduction Q is uniform. Taking expectations
therefore gives the unconditional bound

```
Pr(E and S and not S0)
 <= Pr(E)*(ℓ/M)*E[D]
 <= 6ℓ/(3m-1).
```
