# Research checkpoint

## Completed mathematical scope

The draft refutes Kleinman's Conjecture 3.6.9 using a permutation-closed
family of 30 genuinely cyclic split systems on five taxa. Their minimum
directed split difference is one, but their optimal exact-support recovery
radius is one third, even among arbitrary reconstruction rules. The canonical
average of compatible half-tour scores attains this radius. This rules out
both the literal claim about every corresponding minimum-evolution method
and an interpretation asking only for the best achievable radius.

The universal upper bound uses two positive split metrics, both with minimum
split weight one, at infinity-norm distance two thirds. Their midpoint is a
strict metric. Exact arithmetic verifies every coefficient and all 870
ordered-pair cone certificates. The general proof characterizes the precise
radius of a linear score family for unrestricted real coordinate errors.

## Deferred larger-taxon family

For n taxa, take a circular ordering and exchange two adjacent taxa. Intersect
the two full circular split systems, then take the complete permutation orbit.
The resulting objects may be viewed as an (n-1)-cycle with one two-taxon cherry.
Each object has two compatible tours; average their half-tour scores.

Exploratory exact enumeration gave:

| n | Systems in the orbit | Nontrivial splits per system | Minimum directed split difference | Canonical score radius |
|---:|---:|---:|---:|---:|
| 5 | 30 | 3 | 1 | 1/3 |
| 6 | 180 | 6 | 2 | 1/2 |
| 7 | 1,260 | 10 | 3 | 3/4 |
| 8 | 10,080 | 15 | 4 | 1 |

The observed formula for n >= 6 is radius (n-4)/4, half the conjectured
(n-4)/2. This pattern has not been proved uniformly. A complete proof would
need the minimal split-difference calculation, a coefficient-margin bound
for every pair of objects, and a sharp construction for every n. A universal
reconstruction upper bound matching that score radius also remains to be
established in the larger family. These are not manuscript theorem claims
and are not formal targets. The five-taxon result already settles the
conjecture, so the larger family was stopped at this checkpoint.

## Domain and literature boundary

The general ratio characterization permits arbitrary real error vectors.
Its sign-vector upper witness is not asserted to preserve metric inequalities
for arbitrary feature models. The concrete five-taxon optimality proof uses
a verified strict-metric midpoint and has no such limitation.

The published neighbor-net half-radius guarantee concerns finding a compatible
circular ordering whose full split system contains the true support. Our two
distinct supports share a compatible circular ordering. Exact identification
of the member of the specified family, as in Conjecture 3.6.9, is the task here.

The five-taxon formalization passes its pinned Lean build, complete declaration audit and both Comparator kernels. These checks verify the stated five-taxon result and do not prove the deferred larger-taxon pattern.
