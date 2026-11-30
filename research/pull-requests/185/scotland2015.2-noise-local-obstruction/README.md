# Three random characters can defeat a complete homoplasy-free signal

**Status: Partial.** The high-probability obstruction is proved for trees built from balanced pendant quartets. The original arbitrary-tree statement remains open.

Partial progress on **`scotland2015.2`**, Scotland and Steel's 2015 request for a
high-probability result about maximum parsimony under homoplasy-free signal plus
saturated noise.

Take any binary backbone on `r ≥ 2` leaves and replace each leaf by a balanced
four-leaf subtree. The resulting tree has `n = 4r` taxa. Supply one binary
homoplasy-free character for **every internal split** (`n−3` characters), then
append **three independent uniform random binary characters**. The draft proves

\[
\Pr(T\text{ is globally maximum-parsimonious})\le(255/256)^r\to0.
\]

The noise fraction is only `3/n`, tending to zero. This is a growing-taxon
robustness result. It does not contradict fixed-tree statistical consistency
under i.i.d. sampling.

The bound is exact for survival among the `3^r` balanced local rearrangements.
A constructive repair improves the score by exactly one for every locally
defeated four-leaf subtree. The key is that the three pairings always return the
same Fitch root state set, so their cost differences are independent of the
surrounding tree. Exactly 16 of the 4096 three-column blocks defeat a gadget with
its two signal votes.
The repair can be found from total observed quartet counts, without identifying
the noise columns. For arbitrary alignments the same local optimizer minimizes
the score over the entire balanced rearrangement family in `O(r · columns)` time.

## Files

- [Complete submission archive](submission.zip), including the manuscript, pinned project, and checks.
- [Five-page draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Explicit definitions](lean/ScotlandNoise/Defs.lean),
  [Fitch/grafting proof](lean/ScotlandNoise/Fitch.lean),
  [finite probability proof](lean/ScotlandNoise/Noise.lean), and
  [canonical signal construction](lean/ScotlandNoise/Signal.lean).
- [Independent Challenge](lean/palomar/ScotlandNoise/Challenge.lean),
  [matching Solution](lean/palomar/ScotlandNoise/Solution.lean),
  [Comparator configuration](lean/palomar/ScotlandNoise/comparator.json), and
  [v0.4 metadata](lean/palomar/ScotlandNoise/formalization.yaml).
- [Paper/Lean correspondence](docs/theorem-map.md),
  [literature and scope](docs/literature.md),
  [verification record](docs/verification.md), and
  [exact independent checker](checks/verify.py).
- [Observed-data local optimizer](checks/repair.py), a reference Python program
  returning the chosen pairings and an exact score-improvement certificate.

## Scope and verification

The Lean draft models actual binary trees, Fitch messages, all same-leaf-multiset
competitors, explicit binary characters, and the uniform finite noise space. It
proves the more general canonical-signal theorem with arbitrary characters that
are constant within each quartet. Choosing the macro characters to be all
`2r−3` backbone-edge splits, **including backbone pendant edges**, gives the full
internal-split signal. Classical Fitch correctness, binary tree edge counts, and
the splits-equivalence interpretation are cited background and are not claimed
as newly formalized graph theorems.

**Source-reviewed, uncompiled draft.** No Lean build, kernel axiom audit,
Comparator run or NanoDa execution has been performed. No Palomar submission or
acceptance is claimed. Proof libraries and the Solution contain no intended
holes or added axioms; only the independent Challenge has deliberate theorem
placeholders. The source checker matches all **20** target signatures exactly.

The independent checker passed all 4096 local noise blocks, 2304 grafted score
comparisons, 48 separate internal-state minimizations and four full-split graph
constructions. The PDF was rendered for visual review.

The result does not settle the original question on arbitrary tree shapes or
show that all original splits disappear. A caterpillar *backbone* is allowed;
an unexpanded caterpillar on the original taxa is outside the theorem. Earlier
pure-noise relabeling and shape-bias results are credited, rather than presented
as new.

## Reproduce

Checks requiring only Python:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The optional exact local calculator supports other column counts:

```sh
python3 checks/verify.py --columns 24 --offset 2
```

Its general multinomial output is an exploratory computation, not an additional
submitted Lean theorem.

The observed-data optimizer accepts a JSON file with a `columns` array of binary
strings; consecutive groups of four taxa must be the supplied tree's balanced
pendant quartets:

```sh
python3 checks/repair.py alignment.json
```

`python3 checks/repair.py checks/example.json` runs the included eight-taxon
complete-signal example and returns an exact one-step improvement.

It uses all columns, requires no hidden signal/noise partition, and is an
independently checked reference program rather than Lean-extracted code.

To perform the outstanding compilation and independent proof checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ScotlandNoise/comparator.json
```

The project pins Lean and Mathlib to `v4.37.0-rc1` and the exact Mathlib commit in
the manifest. Comparator is configured to check the independent statements and
allow only Lean's standard `propext`, `Quot.sound` and `Classical.choice` axioms.
The Palomar project path is this directory's `lean/` subdirectory.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex drafted the mathematics,
manuscript, Lean source and checks. No human line-by-line review is claimed.
Apache-2.0; see [LICENSE](LICENSE).
