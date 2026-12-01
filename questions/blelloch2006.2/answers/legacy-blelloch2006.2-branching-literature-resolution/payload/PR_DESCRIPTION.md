## Result: Claimed — literature resolution and sharp recurrence refinement

Question `blelloch2006.2` was already answered by the original authors' expanded
2007 paper, Section 4.4, Lemma 4.10
([DOI 10.1109/TCBB.2007.1070](https://doi.org/10.1109/TCBB.2007.1070)).
It supplies the requested Step 2a trade-off and improves 72^q to 21^q
(20.12^q in the proof). This PR attributes that published solution explicitly.

The added analysis sharpens the displayed normalized recurrence to base
**324/17 = 19.058823529411...**. It proves the exact maximal recurrence and
the finite certificate

`|T(q,q)+1 − (324/17)^q| ≤ 3(72/17)^q`,

with matching two-sided constant bounds. Thus that base is sharp for the
abstract recurrence. The application to the existing algorithm is conditional
on its published work accounting; this is not a BNPP lower bound or a newly
formalized phylogeny solver.

Only one question directory is added, following the Fischer reference layout:
paper, complete reviewed Lean drafts, 11 independent Palomar targets,
exact evaluator, independent checks, v0.4 metadata, and a reproducible archive.

### Literature corrections found while selecting

- `gusfield2010.3`: arbitrary-state Character Removal and the missing-data
  extension were addressed by Gysel–Gusfield (2011),
  [DOI 10.1109/TCBB.2011.27](https://doi.org/10.1109/TCBB.2011.27).
- `gusfield2002.2`: practical direct PPH methods followed in Bafna et al. (2003),
  [DOI 10.1089/10665270360688048](https://doi.org/10.1089/10665270360688048),
  and a simple implemented deterministic linear-time solution in
  Ding–Filkov–Gusfield (2006),
  [DOI 10.1089/cmb.2006.13.522](https://doi.org/10.1089/cmb.2006.13.522).
  These are attributed published answers, not additional claimed new results.

### Verification

Exact checks pass on 1,681 independently evaluated recurrence cells,
1,681 enclosure cells, 101 diagonal budgets, 177 stopping-policy values,
660 potential comparisons, and 2,541 guessing-budget cases.
All 11 Main/Challenge/Solution target signatures match.

**Lean compilation, kernel replay, axiom auditing, Comparator and NanoDa were
not run.** These are source-reviewed uncompiled proof drafts, with no admitted
proofs in the library or Solution. The Challenge contains intentional holes.
See the final `VERIFICATION.md` and archive audit for rendering and packaging.
No Palomar submission or acceptance is claimed.
