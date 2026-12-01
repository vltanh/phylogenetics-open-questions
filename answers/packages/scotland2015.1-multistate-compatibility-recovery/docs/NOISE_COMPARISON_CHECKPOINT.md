# Partial checkpoint: multistate noise and tree shape

**Result: Partial.** This calculation was stopped because it does not give the
growing-taxon separation required by the original Scotland–Steel comparison.
It is outside the paper and Palomar targets. No new priority claim is made for
shape dependence of multistate parsimony scores.

Recorded 29 November 2026 (America/Chicago).

## Established calculation

Let `B` be the six-leaf tree with cherries `{1,2}`, `{0,4}`, `{3,5}`, and let
`C` be the caterpillar whose two cherries are `{1,2}` and `{0,5}`, with leaves
`3,4` encountered between them. For a uniformly random character on an
alphabet of size `r`, direct partition counting gives

\[
\mathbb E[\ell(f,B)-\ell(f,C)]
=\frac{2(r)_3}{r^6}
=\frac{2(r-1)(r-2)}{r^5}>0\qquad(r\ge3).
\]

The exact certificate enumerates all 203 set partitions of six leaves. The
sums of score differences among partitions with respectively 1 through 6
blocks are `(0,0,2,0,0,0)`. A partition with `s` blocks has `(r)_s` injective
state labellings, so this finite certificate proves the displayed identity
for every alphabet size. It is not a Lean proof.

For `r=3,4,5`, the total score differences over all `r^6` labelled characters
are respectively `12,48,120`, agreeing with the partition calculation.
The independent script is `checks/noise_checkpoint.py`; its recorded result
is `checks/noise-checkpoint.json`.

For any fixed finite signal alignment on `B`, sufficiently many independent
uniform noise columns therefore make `C` beat `B` with probability tending
to one. This follows from the law of large numbers applied to the positive
mean above: the fixed signal-score contribution stays bounded while the
noise-score difference grows linearly.

## Why this route was parked

Keeping six taxa fixed while increasing the noise count does not preserve
the exact signal-recovery guarantee proved in the main paper. In particular,
noise patterns repeat, and the noise-pair error term grows with the number
of columns. The calculation therefore does not establish simultaneous
compatibility success and parsimony failure in the intended regime.

What remains is a family with an increasing number of taxa, a quantitative
parsimony noise advantage or fluctuation estimate, and signal balance and
noise growth satisfying the compatibility theorem at the same time. Simply
duplicating leaf states would change the independent uniform-noise model.
No such extension was established in this timebox.

The original binary comparison and the shape-independent binary score
distribution are credited to
[Scotland and Steel (2015)](https://doi.org/10.1093/sysbio/syv008).
The broader multistate score-distribution problem has earlier repository
work under `steel1995.2`; this checkpoint is not a new attempt to solve that
question. The selected `scotland2015.1` question remains Partial.
