# Quantitative configuration bridge (2026-11-30)

**Status: mathematical checkpoint, not a completed Lean endpoint.** This note
supplements PR #468. The original Palomar archive is unchanged: this
`progress/` directory is deliberately outside its payload allowlist.
The full asymptotic statement remains **Partial** pending formal
identification of the network class and the relevant permutation orbits.

## Setup

Fix ℓ >= 3 named leaves and q internal degree-three vertices. The
uniform configuration model pairs all D = 3q+ℓ stubs; q-ℓ = m is
even. Let E mean (i) the leaves meet *distinct* internal parent
vertices and (ii) no two remaining parent stubs are paired, including
two stubs at the same parent. Let S mean the original grouped-stub
graph is simple, and S0 that the cubic generator obtained by
suppressing every parent is simple. Conditional on E, the existing
actual-bijection theorem in `TwoCard/ConfigurationCount.lean`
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

Each of the m*choose(3,2)=3m possible within-vertex stub pairs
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
marking union bound already represented in
`TwoCard/Probability.lean`.

On E, if the original graph is simple but its cubic reduction is not,
some marked edge must be defective. An unmarked loop or unmarked
parallel pair would survive untouched in the original graph. A marked
loop itself may also make the original nonsimple; the implication to a
marked defect remains valid. The actual graph-event implication is
recorded in `TwoCard/ConfigurationGraph.lean`.

Conditional on E, the reduction Q is uniform. Taking expectations
therefore gives the unconditional bound

```
Pr(E and S and not S0)
 <= Pr(E)*(ℓ/M)*E[D]
 <= 6ℓ/(3m-1).
```

This improves the coarser 8ℓ/(3m) bound and completes the **hand
probability estimate** for the cubic-simplicity bridge. It uses no
heuristic independence assumption about marked edges.

## 4. Consequences and limits

Known cubic-configuration results give Pr(S0)->exp(-2)>0, and a
uniform simple cubic graph is three-connected and asymmetric with
probability 1-o(1). From the bounds above,

```
Pr(S) >= Pr(E)*Pr(S0) -> exp(-2),
Pr(E and S0 | S) -> 1.
```

The first displayed inequality also implies that Pr(S) is bounded
away from zero. Together with Pr(E^c)->0 and the defect bound,
one obtains the more precise Pr(S)->exp(-2).

McKay--Wormald (1984), Corollary 3.7, concerns the **expected
number of nonidentity automorphisms** for bounded-degree sequences.
The sequence with ℓ degree-one and q degree-three vertices meets
its hypotheses: the number of degree-one vertices is fixed, the
number of degree-two vertices is zero, and the maximum degree is
three. Conditioning on the network event of asymptotically positive
probability preserves the o(1) expected *leaf-fixing* stabilizer
excess. The finite orbit inequality in `TwoCard/OrbitTransfer.lean`
then supplies the intended change of measure **once** the actual
network class and internal-vertex relabelling action are defined and
matched to it.

The remaining *formal* bridge is therefore concrete, but nontrivial:
formalize the exact simple-network class and blob contraction;
prove its positive-probability membership from three-connected cubic
decorations; and define the real internal-permutation action with the
required orbit/stabilizer identifications. These are **not** assumed as
axioms or silently replaced by a generic action. The question-level
status remains Partial.

## Independent checks

`progress/defect_probability.py` exhaustively enumerates all 15
pairings for m=2 and all 10,395 pairings for m=4. It verifies the
two expectation formulas, the literal D inequality and the strict
bound, with exact rational arithmetic. It does not certify the
unbounded theorem or execute Lean.

## Primary sources

- B. Bollobás (1980), *A Probabilistic Proof of an Asymptotic
  Formula for the Number of Labelled Regular Graphs*,
  DOI 10.1016/S0195-6698(80)80030-8.
- N. C. Wormald (1981), *The asymptotic connectivity of labelled
  regular graphs*, DOI 10.1016/S0095-8956(81)80021-4.
- B. D. McKay and N. C. Wormald (1984), *Automorphisms of random
  graphs with specified vertices*, DOI 10.1007/BF02579144,
  especially Corollary 3.7 and Lemma 3.9.
