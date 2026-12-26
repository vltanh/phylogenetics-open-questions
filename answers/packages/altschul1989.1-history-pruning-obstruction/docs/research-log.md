# Research and verification record

## Selection and relation to the source question

Catalogue: `altschul1989.1`, **Alignment optimization**, Altschul (1989), *Gap Costs for Multiple Sequence Alignment*. The recorded question asks how much Carrillo–Lipman node/history elimination and dominated-history elimination save in general, under natural or quasi-natural costs. The catalogue locates it in “Per Node Time and Space Complexity,” p.305.

The candidate was selected because it admits a concrete extremal construction in the intended natural-affine-SP model, rather than a theorem about an abstract optimization object with the central correspondence assumed. Repository and PR searches available to the parent agent found no earlier attempt under this question ID. This avoids the heavily attempted `kececioglu1993.5` and other excluded question IDs.

The original publisher PDF for [Altschul's article](https://doi.org/10.1016/S0022-5193(89)80196-1) was inaccessible in this session. The exact question is therefore taken from the catalogue. The later primary source independently inspected in full text is [Starrett's 2008 dissertation](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf), *Optimal Alignment of Multiple Sequence Alignments*. Its natural-gap scoring, ordered-partition shape representation, and Chapter 6 definition of dominance over every extension support the model used here. The unpruned ordered-partition count was already known and is explicitly credited.

No matching strict-exposure construction or simultaneous near-optimal-supplied-incumbent survivor statement was found in the inspected material. That is a bounded novelty audit, not a global guarantee of novelty. A full original-article and forward-citation review remains appropriate before a publication claim.

## Result established

The parent agent developed the initial `x_i z` construction and independently wrote an actual-column projection scorer. The child agent checked the construction and developed the concrete semantics, Lean draft, paper, and package. Parent-agent source review covered the cost model, pair identity, global optimum proof, permutation injection, count bounds, and explicit incumbent.

At the node consuming all private letters, every ordered partition is realized. Reversing its blocks for the common-letter suffix exposes it strictly against all other histories. The exact pair contributions to the difference are `g−δ`, `δ`, and `g`, respectively for a newly tied pair, a broken tie, and a reversed order. Summing proves strict exposure whenever `0<δ<g`.

Every history has a synchronous completion of cost at most `C0=2(g+e)·binom(n,2)`. A genuine feasible incumbent emits private letters singly, then the last row's common letter, then all other common letters. Its score is `C0+(g+2e)(n−1)>C0`. With `g=e=1` and `δ=1/n`, the actual optimum is `(4−1/n)·binom(n,2)`, giving ratio `1+7/(4n−1)`.

## Corrections made during independent review

An early observation used the baseline `C0` and discussed exact-incumbent behavior. That is insufficient for a solver seeking one optimum: pruning at `lower_bound ≥ incumbent` can remove histories whose best completion equals the bound. The final theorem uses a **strictly larger feasible incumbent** and proves a completion **strictly below** it for every history. There is no exact-incumbent survival claim.

The result concerns a **supplied** incumbent. On these easy instances an adaptive solver can immediately find the synchronous optimum. Therefore the theorem is not a runtime lower bound against arbitrary exact algorithms or initializations.

Universal dominance is quantified over **all** legal continuations. Exposing continuations can cost more than the incumbent. A hybrid dominance test restricted to completions below the incumbent is not analyzed. The final theorem concerns universal dominance and independent bound tests, not every possible combined pruning method.

The alphabet has size `n+1`; the near-optimal family has **n-dependent** mismatch cost `4−1/n`. No fixed-alphabet or fixed-parameter version is claimed.

## Deferred questions from the initial throughput screen

- `kececioglu1993.4`: the 1993 maximum-weight-trace constant-factor approximation question was checked in the primary source, [K93a.pdf](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf). A simple feasible trace or a restricted special case does not settle the requested approximation guarantee. No new general constant-factor result was established, so the route was stopped.
- `reinert1997.1`: the later primary paper [A Polyhedral Approach to Sequence Alignment Problems](https://www2.cs.arizona.edu/people/kece/Research/papers/KLMMRV98.ps), DOI [10.1016/S0166-218X(00)00194-3](https://doi.org/10.1016/S0166-218X(00)00194-3), already provides separation for important cycle/clique classes. Repackaging those algorithms would not meet the novelty requirement. No new unhandled family was proved here.
- `ravi1998.1`: the primary [Ravi–Kececioglu source](https://www2.cs.arizona.edu/people/kece/Research/papers/RK98.ps) gives approximation bounds for regular tree structures. An irregular-tree coefficient recurrence was explored but not carried through a complete independent novelty/proof audit; no theorem from that route is claimed or included.

These routes are recorded for continuity and are not additional question submissions.

## Formalization and reproducibility

Definitions include actual column matrices and increasing emission-time placements. Every staged history/suffix pair has a constructed placement and a proved score equality. The affine scorer operates on projected moves; it removes double gaps by construction and remembers gap orientation. The exact optimum is proved separately for all actual column matrices and for all placements. The proof does not assume the optimum, the exposure inequality, or the core alignment-to-score bridge as a certificate.

The independent Palomar Challenge imports only Mathlib and has a byte-identical copy of shared definitions. Its sixteen theorem statements exactly match the library and Solution signatures. Only the Challenge contains intentional theorem holes. Static checks scan all substantive Lean sources and Solution for admissions or custom axioms, validate v0.4 metadata, and record the expected compilation state.

The Python audit uses exact rational arithmetic and an actual-column scorer. It exhausts all history pairs for `n=2,3,4`, checks all thirteen two-row paths, exhausts all alignments for three length-two rows for several parameter settings, verifies the actual incumbent and strict baseline slack, and reproduces the exact near-ratio. The report is `checks/verification.json`.

**No Lean compilation, kernel check, Comparator, NanoDa, or axiom-print execution has been performed.** The deliverable is a complete, mathematically and statically reviewed proof draft, ready for those submission checks. The original catalogue question remains **Partial**: quasi-natural costs, fixed alphabets, distributional savings, adaptive solver behavior, and stronger hybrid pruning remain outside this result.
