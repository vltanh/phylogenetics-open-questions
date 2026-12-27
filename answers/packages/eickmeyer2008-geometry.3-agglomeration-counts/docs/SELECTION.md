# Distance-based inference: selection and independent review

Audit date: 2026-11-29 (America/Chicago). Repository base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository screening

The current `questions.tsv` contains 131 theoretical entries in the exact
`Distance-based inference` family. The initial distance-keyword PR search was
insufficient: an exact question search found work it missed. The corrected audit
enumerated every PR, open and closed, from #1 through #286 and compared titles
and bodies against all 131 question identifiers. It also examined the main-tree
directories, searched related topic terms, and checked matching branch names.

Prior work excluded from this round:

| Question | Prior PR |
|---|---|
| `tria2010.3` | #14: strict SBiX improvement cycle |
| `gilks2011.1` | #26: deterministic and stochastic NJ error propagation |
| `kim2019.1` | #26: central admixture stability |
| `eickmeyer2008.2` | #139: six-taxon NJ Euclidean radii |
| `farach1995.2` | #152: bounded-rate dating and rooting |
| `denis2003.2` | #173: nonbinary minimum-evolution failure |

No matching prior question work was found for `haws2011.1`,
`fiorini2012.1`, or `eickmeyer2008-geometry.3`. Branch searches for
`haws` and `fiorini` returned no branches; `eickmeyer` returned only the
already excluded radius branch. An issue search for the three source stems
returned no issues. These checks are a targeted novelty screen, not a proof of
historical priority.

## Literature correction and parked routes

`rzhetsky1992.1` is answered by Rzhetsky and Nei (1993), *Theoretical foundation
of the minimum-evolution method of phylogenetic inference*, Molecular Biology
and Evolution 10(5), 1073-1095,
https://academic.oup.com/mbe/article/10/5/1073/1037508 . The published abstract
explicitly states the arbitrary-bifurcating-tree OLS expected-length result
announced in 1992. It is not a new result of this round.

`eickmeyer2008-geometry.2` was examined and parked: computing a margin for one
fixed execution cone does not solve the requested distance to the boundary of
the union of cones for one output topology. Generic exponential cone
enumeration would not meet the intended efficient-algorithm goal.

The nearby per-topology counting question is more tractable. Its shelling and
hook-length formulas have substantial prior literature (Gao--Peng and
Shah--Zaman). The package must credit these formulas and distinguish the NJ
application and implementation from a new general counting theorem.

For `farach1995.1`, Agarwala et al.'s published hardness of two-sided
L-infinity tree fitting was located. A direct assertion that it settles the
one-sided minimum-increment question would require a verified reduction
preserving nonnegative tree edges. No such inference is claimed here.

## Independent mathematical checks

- NJ: literal full-graph cherry merging agrees with the root hook formula on
  all 11,464 labelled binary trees with three through eight leaves. Aggregate
  cone totals are 450, 9,450 and 264,600 at six, seven and eight leaves.
- NJ: one sampled history on each of 1,069 trees through seven leaves gives a
  strict metric realizing the intended unique Q-minimum at every step above
  four leaves, with exactly the complementary-pair tie at four leaves.
- BME gluing: 4,128 literal internal-edge cuts through seven leaves satisfy
  exact unit cut mass, normalized attachment profiles, the linear marginal
  identities, and the outer-product cross block.
- Cycle: 1,946 nonempty low-cut families and 2,746 exact cut certificates
  through seven leaves satisfy the common-boundary, two-clade representation,
  product-deficit and disjoint-clade packing statements.

These finite checks test the model bridges and algebra. They are not proofs
for arbitrary trees and do not replace the manuscripts or Lean verification.

## Review corrections

The TBR edge statement requires both exposed endpoints actually to occur in
the BME vertex set. An exposure predicate alone also admits empty vertex sets;
the final formal interface must include endpoint witnesses and distinctness.
The NJ cone sampler must output an unordered/canonical terminal edge, because
the two last vertex orders represent one cone. Counting is linear in arithmetic
operations; this does not imply linear bit complexity or linear-time sampling.
The cycle half-interval splits are pairwise incompatible only after the parity
decomposition: one distinct family duplicated for even size, and two families
plus a singleton for odd size.
