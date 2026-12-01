# Multistate cherry likelihood bounds

Research draft for **`hendy2003.4`**: extend the clock-like binary likelihood
bounds of Hendy and Holland to JC, K2P and K3P.

**Result status: Claimed.** The draft answers the catalogue's four-state
extension request for the original homogeneous molecular-clock setting, for
every number of taxa. The clock condition already belongs to the original
theorem; removing it is a separate problem. This unpublished complete result remains Claimed after the formal checks below.

The bound works for any number of taxa and every finite group
`G = (Z/2Z)^k`. An explicit independent-edge Markov calculation gives the
cherry difference/outside-pattern factorization and an exact swap symmetry.
The resulting correction is the optimal one for that stated relaxation.
The package includes a pooled two-leaf bound and a stronger, exact JC pair
bound, with an exact rational recursive pruning CLI.

**Verification status:** the pinned project builds, and all **36 original targets pass both Lean and NanoDa**. A full enforcing audit checks **198 declarations**, allowing only the three standard axioms.
The 36 standalone Challenge/Solution targets have matching statements and
literally copied independent definitions. Specialist priority review remains
necessary.

## Main formula

For cell counts `n[d,r,g]`, let `M[d,r] = sum_g n[d,r,g]` and

$$
\Gamma(n)=\prod_{d,r,g}
\left(\frac{n_{d,r,g}+n_{d,r,g+d}}{2M_{d,r}}\right)^{n_{d,r,g}},
$$

with an empty cell contributing one. Then

$$
L(\text{full tree})\le
L(\text{cherry})\,L(\text{outside tree})\,\Gamma(n).
$$

The two restricted likelihoods use projected counts from the same original
alignment. The proof derives their probability factorization; it does not
assume that the two empirical data tables are independent.

For two states this recovers the original correction, with complementary
pairs counted once as in Hendy--Holland Equation (14). For four states every
nonzero difference creates two two-element swap orbits.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Complete submission archive](submission.zip).
- [Exact CLI](checks/cherry_bound.py), [input example](checks/example.json),
  [exact pruning evidence](checks/example_result.json), and [independent checks](checks/verify.py).
- [Literature and stopped-route record](docs/literature.md),
  [theorem map](docs/theorem-map.md), [verification record](docs/verification.md),
  and [submission instructions](docs/submission.md).
- `lean/CherryBounds/`: explicit models and checked proofs.
- `lean/palomar/CherryBounds/`: independent Challenge, Solution, strict
  Comparator configuration and v0.4 metadata.

## Run the bound

```sh
python checks/cherry_bound.py checks/example.json --model jc
python checks/cherry_bound.py checks/example.json --model jc --optimize-order
python checks/cherry_bound.py checks/example.json --incumbent 1/10000000000000000000000
```

`--model group` (the default) uses the exact relaxation `Q(0) >= Q(d)` and is
valid for CFN/K2P/K3P equal-arm kernels. `--model jc` requires four states and
uses the exact JC pair maximum

$$
p_*^a((1-p_*)/3)^b,
\qquad p_*=\max(1/4,a/(a+b)).
$$

An incumbent must be a certified feasible likelihood in **relative-pattern
units**. The CLI also reports the ordered-pattern bound, obtained by dividing
by `q^N`. It computes a topology upper bound, not an unrestricted ML estimate.
Its default follows one deterministic cherry-removal order. The optional
order optimization has exponential worst-case cost. Exact rational bit sizes
can grow with sequence length.

The included 16-site example gives a wrong-topology bound of `2^(-76)`.
A separately evaluated, finite-positive JC clock incumbent is about
**28.439 times the bound**, so that topology is rigorously discarded.

## Checks and limitations

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

The exact checks cover latent experiments on 2, 4 and 8 states; cell
relaxation maxima; all 81 four-state count vectors with entries 0--2; pooled
and JC pair bounds; original binary correction identities; actual five-leaf
CFN/JC/K2P/K3P likelihoods; and a positive JC counterexample when the two
cherry kernels differ.

Equal cherry kernels are required. A homogeneous molecular clock supplies
them throughout recursive pruning. Cell-relaxation sharpness does not imply
attainment by a tree; pooled sharpness does not imply an exact Kimura pair
MLE. The Python loops and graph parser are not extracted from Lean. The Lean
library proves the independent-edge observation model, its bound, and the
composition/pruning certificate.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`. Reproduce the performed formal checks from `lean/` with `lake build`, `lake env lean scripts/Audit.lean`, `lake env lean scripts/FullAudit.lean`, and `lake env lake comparator --config=palomar/CherryBounds/comparator.json` in a provisioned Comparator environment. Build and verify the refreshed archive with `python checks/package.py` and `python checks/package.py --check`. No Palomar submission or human endorsement is claimed.
