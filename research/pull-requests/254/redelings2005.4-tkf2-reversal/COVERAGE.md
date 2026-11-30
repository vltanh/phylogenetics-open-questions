# Paper–Lean correspondence

Every novel numbered result in the paper has an exact independent Challenge signature and complete uncompiled proof source. This is a source-reviewed draft, not a claim that Lean's kernel has accepted the files.

| Paper result | Main Lean declarations | What is proved |
|---|---|---|
| Theorem 1: local criterion | `scalarGap_criterion`, `kernel_gap_criterion`, `profile_weight_factorization`, `profileWeight_reversal` | Necessary-and-sufficient gap identities, their sufficient direction with zero weights, and the bridge to the ordinary flattened HMM path product |
| Theorem 2: fragment marginal | `finite_boundary_marginal`, `fragmentMarginal_eq_wordWeight`, `tkf2_hidden_fragment_formula`, `geometricLift_balanced` | Actual finite boundary-mask sum, exact start/internal/end lift, and preservation of balance identities |
| Theorem 3: model instantiation | `tkf_balance_identity`, `fragmentKernel_balanced`, `tkf2Kernel_balanced`, `tkf2_profile_reversal`, `tkf2_marginal_reversal` | The concrete physical-rate formulas, including time zero, imply reversal invariance of the exact TKF2 marginal law |
| Theorem 3: profiles | `reverseGap_involutive`, `reverseProfile_involutive`, `rowLength_reverse`, `homology_reverse` | Involution, row lengths, and transposed zero-based matched-position coordinates |
| Theorem 3: emitted alignments | `reverseAlignment_involutive`, `reverseAlignment_valid`, `alignment_rows_reverse`, `alignment_homology_reverse`, `emissionWeight_reverse`, `tkf2_joint_reversal`, `tkf2_reversal_complete` | Valid gap interleavings, exact residue row order, all homology coordinates, and full joint emitted-alignment probability |
| Corollary 4 | `conditional_reversal` | Exact conditional-weight transformation by the row-prior ratio; Lean additionally handles the totalized zero-denominator case |

There are **25 targets**. Definitions are copied verbatim into the independent Challenge from `Defs.lean`, `FragmentDefs.lean`, and `AlignmentDefs.lean`. Its only import is Mathlib. The Solution imports the proof library and states exactly the same target signatures. `definition_names` is empty because the concrete definitions are fixed dependencies, not permitted definition holes; `definitions.json` separately records their inventory and source hash.

## Representation and assumptions

An ordinary alignment is represented by its unique decomposition into gap blocks and matched pairs. A gap block contains an insertion/deletion state word and its two unmatched residue words in row order. `ValidAlignment` enforces the row-count constraints. This representation is the one explicitly used in the paper and does not carry fragment boundaries.

`profileWeight` is defined as the usual HMM product along `profileWord`. The gap-factorization theorem is proved; the probability invariance is not built into the definition. `fragmentMarginal` is the literal sum over all Boolean boundary masks on the intercolumn edges. The product-of-sums calculation derives its value.

`Rates` contains only standard physical constraints. The model-specific identity `β = ρ(1−α)κ` is derived from the explicit formulas. Neither `Balanced` nor the desired reversal identity appears as a hypothesis of the TKF2 main theorem. Reversible substitution detailed balance is the standard model condition for the emitted-alignment extension; indel-profile invariance needs no substitution assumptions.

## Established background and scope limits

- The known continuous-time TKF descendant-family representation identifies the concrete fragment kernel with the biological process. The paper cites Holmes–Bruno and Fleißner–Metzler–von Haeseler, and checks the lifted joint table against Large–Holmes. This published representation is not re-formalized as a CTMC construction.
- Standard independent-site reversible substitutions identify the matched emission factor with `π(x)P_t(x,y)`. The formal source uses that explicit detailed-balance condition.
- The Python implementation is not extracted from Lean. Its linear running time follows from the displayed single scan and per-block passes; a machine-level cost model is not part of the formal development.
- The exact rational example distinguishing plain row exchange is checked directly by `checks/verify.py`; it is an unnumbered illustration in the paper.
- No arbitrary fragment-length or globally shared multi-branch-fragmentation extension is claimed.

There is no newly asserted conditional bridge left between the defined finite TKF2 alignment law and the main reversal theorem. Compilation, kernel checking, and human review remain pending.
