# Exponentially many legal separators with missing data

**Question:** [`gusfield2010.2`](https://doi.org/10.1089/cmb.2009.0200), the 2010 question about extending the complete-data separator enumeration bound to missing data.

**Result:** for every `r ≥ 1`, a binary partial-character matrix with `2r+2` characters and `5r+2` taxa has **exactly `2^r` minimal separators of one specified pair**, all legal. Every character has both states observed; every row observes exactly two characters; the partition-intersection graph is connected; and filling missing entries by zero gives a perfect phylogeny on a star. The bound obstructs explicit enumeration even on feasible binary inputs.

The standard parallel-path example supplies the graph. This package gives the literal character matrix, its graph identity, an exact classification of all separators of the distinguished pair, and the perfect completion. Publication priority for this application is unconfirmed. It does not establish NP-hardness of compatibility or exclude compact formulations.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical definitions](lean/MissingSeparators/Defs.lean), [Lean proof draft](lean/MissingSeparators/Main.lean), and [connectivity, row distinctness and separator sizes](lean/MissingSeparators/Extras.lean).
- [Independent Challenge](lean/palomar/MissingSeparators/Challenge.lean), [Solution](lean/palomar/MissingSeparators/Solution.lean), [comparator configuration](lean/palomar/MissingSeparators/comparator.json), and [v0.4 metadata](lean/palomar/MissingSeparators/formalization.yaml).
- [Independent matrix/graph checks](checks/verify.py) and [recorded results](checks/verification.json).

## Review and formal boundary

This is a **source-reviewed, uncompiled Lean draft**, as permitted by the task. No kernel verification, axiom audit result, Comparator/NanoDa success, external submission, or human review is claimed. The library and Solution contain no `sorry`, `admit`, problem-specific axioms, or `native_decide`; only Challenge contains its deliberate statement holes. Source checks establish file alignment, not elaboration correctness.

`piAdj` is derived from observed matrix entries. `MinimalSeparator` uses actual finite walks and quantifies over all proper subsets. It does not assume the desired branch characterization. `ConvexStarCompletion` gives the concrete tree and verifies connected state fibres. These definitions prevent a conditional graph-to-model bridge from being hidden in the main result.

| Paper | Lean |
| --- | --- |
| Matrix dimensions/observations | `column_card`, `row_card`, `row_support_two`, `both_states_observed` |
| Lemma 1 graph identity | `piAdj_iff` |
| Lemma 2 perfect completion | `convex_star_completion` |
| Equation (1) | `separation_iff` |
| Theorem 3 exact classification | `minimal_iff_choice`, `cut_injective` |
| Theorem 3 legality/count | `family_sound`, `separator_family_card` |
| Theorem 3 separator size | `cutFin_card` |
| Distinct rows and graph connectivity | `matrix_injective`, `piAdj_connected` |

All finite construction claims in the paper have matching Lean targets, including row distinctness, graph connectivity and the size of each separator. The output-writing complexity consequence is explained in the paper; machine-cost semantics are outside the formal scope.

## Reproduce

Run the completed, compiler-independent checks:

```sh
python checks/verify.py
python lean/scripts/package.py --check
```

The first check exhausts **17,476 arbitrary deleted sets** for `r=0..3`, checks **2,047 constructed separators** for `r=0..10`, and verifies the literal star fibres. These finite checks supplement the uniform proof.

Replay formal verification in an environment with the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MissingSeparators/comparator.json
```

The project path for Palomar is `gusfield2010.2-missing-data-separators/lean`. The metadata and independent statement package are prepared; compilation and comparator acceptance remain pending. To regenerate the Challenge after a deliberate source change, run `python lean/scripts/package.py` and review the diff.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex developed the draft and checks. The graph construction is standard; the cited source defines the phylogenetic question. Apache-2.0, under the repository license.
