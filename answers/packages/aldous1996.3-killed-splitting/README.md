# Survival conditioning in continuous-time beta splitting

**Partial · aldous1996.3.** Homogeneous fragmentation embeds the Aldous family in continuous time on a finite set of tagged tips. Competing exponential clocks govern visible splitting and killing of each occupied block. When all tags must reach singleton blocks alive, the sampled topology retains its original distribution at every size exactly when killing and visible splitting have a common rate ratio across sizes, under a two-shape support condition satisfied by every full-support beta law. The deterministic comb is a separate exception. [Paper](docs/paper.pdf) · [Original question](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf)

A constant positive block-killing rate skews a four-tip tree toward the comb. For a fair equal-mass splitting rule with killing rate one, the balanced probability falls from 3/7 to 7/19. The remaining question is a forward population process whose living species and extinction hazards are defined independently of the eventual sample. The conditional process in this paper uses the number of sampled labels in a block. [Homogeneous fragmentation embedding](https://arxiv.org/abs/2608.18320) · [Sampling-consistency characterization](https://doi.org/10.1214/07-AOP377) · [Sainudiin and Véber’s distinct forward model with freezing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4892442/)

## Verification

**AI reviewed and Lean verified within the following scope.** Finite tree survival products, rotation support, proportional killing, the comb exception and the quartet tilt. Exponential race probabilities and the fragmentation model are external inputs.

An independent rational enumeration tests survival weights and the quartet tilt. The build uses the pinned Mathlib manifest. The Challenge holds the shared definitions and theorem statements with intentional proof placeholders. The library and Solution use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Run these commands from the package directory.

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_challenge_defs.py --check
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
```

[Solution](lean/palomar/KilledSplit/Solution.lean) · [Comparator configuration](lean/palomar/KilledSplit/comparator.json) · [Metadata](lean/palomar/KilledSplit/formalization.yaml) · [Credits](docs/CREDITS.md)

Comparator and NanoDa require separate execution.
