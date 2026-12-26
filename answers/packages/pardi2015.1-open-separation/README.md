# A common stem shift obstruction to indistinguishable networks

A draft reduces a mixed NELP counterexample to a realizable common additive factor on stem lengths. On the NELP side every outgoing length at some nonroot branching vertex must be a signed sum of lengths strictly below it. These independent constraints exclude generic assignments even with multivalued edges. A finite search decides each fixed rational NELP instance.

[Question](../../../questions/pardi2015.1.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Supplement](https://doi.org/10.1371/journal.pcbi.1004135.s001)

Theorem 2 gives an equivalence for existence of a counterexample. A common additive factor must work for every row of weak displays, and the residual rows must come from a single network. The conjecture remains open. For the single-valued corollary see Section 1 and the [recognition paper](../pardi2015.2-nelp-recognition/docs/paper.pdf).

## Exact search

The [program](decide.py) takes a rational funnel-free NELP network as JSON. Use `r` for the root and string vertex names. Sinks are taxon labels. Each outgoing neighbor maps to its finite positive length set, represented as a JSON array of integers or quoted rationals. Run from this directory using Python with the standard library

```sh
echo '{"r":{"b":[1]},"b":{"x":[2],"w":[1]},"w":{"x":[2],"y":[1]}}' | python3 -B decide.py screen
echo '{"r":{"b":[1]},"b":{"x":[2],"w":[1]},"w":{"x":[2],"y":[1]}}' | python3 -B decide.py
python3 -B check.py
```

The `screen` mode tests additive factors on singleton and fork rows of each nonroot branching cone. Output `excluded` certifies there is no indistinguishable funnel-free violator. Output `unresolved` indicates that some cone passes these necessary tests.

The default mode enumerates internal depth subsets and all vertex identifications, then compares full displays. It prints `excluded` or an edge list for a mixed competitor with exact rational lengths. Output names prefixed `internal:` denote the induced internal vertices and `label:` denotes the supplied taxa and root. Theorem 4 bounds the search, but it can exhaust memory or time even on small networks. An interrupted search has no conclusion.

The [tests](check.py) compare the additive test with explicit finite factors, check the nonrectangular example of Section 4 and verify a collision arising from different choices on the same edge.

## Proof map

Lean proves the child bijection from path and fork hypotheses, stem identities from local transfer, descent for zero shift sets, recurrence at each allowed shift, the additive test, connectivity and overlap steps, independent signed constraints, and subset bounds on path multiplicity. The paper uses the published network lemmas to establish the inputs, interprets the graph constructions and proves the search complete. The program is separate.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/StemShift/Solution.lean). The [Challenge](lean/palomar/StemShift/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `StemShiftChallenge` | Manuscript or source |
|---|---|
| `openCase` | Section 1, open separation |
| `children` | Section 2, child and length correspondence |
| `fixed` | Section 2, child and length correspondence |
| `rows` | Section 2, child and length correspondence |
| `recurs` | Section 4, row tests |
| `descent` | Section 3, descent |
| `repetition` | Section 4, row tests |
| `rigid` | Sections 3 and 4, descent by exclusion of recurrence |
| `test` | Section 4, row tests |
| `endpoints` | Section 3, translating keys |
| `stem` | Section 3, root construction |
| `assemble` | Section 3, connectivity and collision |
| `overlap` | Section 3, connectivity and collision |
| `collision` | Section 3, connectivity and collision |
| `relations` | Section 4, repeated forks and independent constraints |
| `independent` | Section 4, repeated forks and independent constraints |
| `extreme` | Section 4, repeated forks and independent constraints |
| `descendant` | Section 4, repeated forks and independent constraints |
| `singleRow` | Section 4, repeated forks and independent constraints |
| `sameDepths` | Section 5, depth subsets and bounds |
| `multiplicity` | Section 5, depth subsets and bounds |
| `occurrences` | Section 5, depth subsets and bounds |
| `shortBound` | Section 5, depth subsets and bounds |
