# Audit of the center-star refinement package

All 13 original targets at PR #574 head `42cb77b6a39cda21ca035ee69aa58e3d3441f798` are proved with their original types and hypotheses. Final batch 3960 builds the entire project and audits all 13 Solution theorems. The enforcing audit imports every mathematical module and Solution with `import all`, zips each module name with its declaration data, and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. It checks 457 declarations, including private auxiliaries. Both actual Comparator kernels accept all targets with process exit 0. Source hashes and configuration provenance are in `checks/target-fidelity.json`, `checks/lean-source-sha256.json` and `checks/kernel-verification.json`.

## Source question and literature

The literal catalogue question is Carrillo–Lipman (1988), Section 8 p. 1081: methods giving good estimated paths to tighten the exact-search region. Their Section 7 pp. 1078–1079 proposes a center with optimal pair projections, explicitly recognizes remaining ambiguity, and suggests recursive lower-dimensional alignment. The full original paper was read before classifying the result. It also discusses broader path measures; this package's exact decomposition concerns additive column SP costs, and its approximation concerns metric costs.

Gusfield (1993), published Section 2, Lemma 2.1, Theorem 2.1 and Corollary 2.1 pp. 145–146, gives the efficient center-star construction and factor `2(k−1)/k`. The corollary's following paragraph explicitly identifies its use as a Carrillo–Lipman upper bound. The author manuscript uses different section numbering; the package bibliography now points out the published locator. Bafna–Lawler–Pevzner (1997), Sections 3–7, supplies larger-subset assembly and `2−l/k` guarantees with polynomial running time for fixed `l`. The full paper was reviewed, including compatibility, weighted clique assembly and the deterministic fixed-parameter-in-the-subset construction. These are published answers to the metric estimated-path request. An invented requirement to find the exact best refinement would misstate the original question.

Bonizzoni–Della Vedova (2001), Lemma 3 p. 66, proves the duplicate-row copying observation by selecting a favorable representative. Takács–Grolmusz (2021), Theorem 2, restates it. Their definitions and relevant proof were checked; the full latter article was also read through its primary full-text XML. The package manuscript selects representatives independently and uniformly across classes. Lean follows that actual construction using exact finite averages over the product of row fibers, then copies each chosen gapped row and removes all-gap columns. It does not replace the choice by a different joint distribution. The generic helper requires nonnegative symmetric zero-diagonal costs; no triangle inequality is needed for grouping. It additionally permits repeated or empty labelled words; the original `grouped_value` retains its nonempty/injective hypotheses.

Elias (2006), Section 2 pp. 1324–1328, proves binary SP-alignment hardness for every metric, including the unit metric. Its definitions, complete SP reduction, canonicalization and threshold equivalence were read. The package's delimiter reduction transfers that SP problem to a fixed input-center refinement. Elias's Section 3 problem named “Star Alignment” optimizes a Steiner string and is a different objective; it is not used as the hardness source. We claim no formalization of Elias's reduction or complexity classes.

Repository/PR catalogue searches for the question identifier and prescribed-star/slot-refinement constructions, together with bounded primary-literature searches, found no separate exact duplicate of the complete unique-center one-slot package. Ordinary star assembly, duplicate-row elimination, standard multidimensional alignment DP and the metric approximation are established results and are credited accordingly. Absence from this bounded search is not a priority proof.

## Target and proof correspondence

| Manuscript | Original Lean targets | Verified argument |
| --- | --- | --- |
| Theorem 1, independent slots | `block_bijection`, `cost_append`, `independent_minima`, `refinement_value` | Split the actual column list at center letters; prove projection parsing commutes with splitting; interleave actual slot alignments; derive exact additivity and independent attained minima. |
| Theorem 2, weighted slot DP | `grouped_value`, `last_column`, `table_size` | Actual uniform representative product and row copying; exact multiplicity/empty-row cost; remove and append the actual last live column; count prefix states and masks. |
| Theorem 3, incumbent and allowances | `metric_incumbent`, `allowance_drop` | Actual pair minima, projection costs, per-column triangle bounds, and center averaging; exact arithmetic drop and sublevel monotonicity. `slot_replacement` proves the stated slotwise cost consequence from Theorem 1 additivity. |
| Theorem 4, forced one-slot reduction | `data_center_margin`, `gadget_unique`, `gadget_value`, `decision_shift` | Attain length-difference lower bounds only by matches/insertions; prove concrete delimiter embeddings unique; derive strict center sums; identify all actual optimal-spoke alignments with the concrete two-anchor profile; compute its exact suffix-slot value and threshold shift. |

All original headers match across the complete library, Challenge and Solution. The independent Challenge still defines its own model under the same names and imports only Mathlib. `Profile` holds concrete anchors and slot words plus their defining center-live/empty conditions, without assumed decomposition or optimality. `distance`, `optimum`, `refineValue` and `starValue` remain infima over the original actual pair/whole alignments. Finite attainable minima are proved from input-symbol support and the clean-alignment length bound; no minimum or recurrence correctness is postulated. The binary-to-ternary alphabet bridge is proved by actual column lifting and lowering. The delimiter is a letter (`Mark.none`), distinct from the outer alignment gap.

The source-route check covers all four numbered manuscript theorems and reports zero differences. Two explicit references were added in the gadget proof to name the slot decomposition and weighted slot result it already applies. The published Gusfield locator was clarified. No mathematical statement or proof-construction departure was needed.

## Configuration and representation repair

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lake file and manifest remain byte-identical to the raw PR. No compiler port occurred. Comparator configuration alone changes from obsolete `external_kernels` to `enable_nanoda: true`; no target is removed or permitted axiom added.

One original proof expression inside `gadget` changes from `by omega` to explicit Nat lemmas. The old tactic generated module-private helper names that differed in Defs and the separately compiled identical Challenge, and Comparator rejected them. The explicit proof avoids that module-dependent naming boundary. Every computational expression and Fin bound is unchanged; `scripts/OriginalModel.lean` retains the raw definition and proves every old/new gadget value equal by `rfl`. No model assumption is added. `data_center_margin` moves unchanged into GadgetUnique to expose its original lemma before the concrete strict-center proof.

## Formal boundaries and independent checks

The 13 original targets certify the actual alignment-level mathematics. The paper's RAM/bit complexity accounting, trie grouping, traceback storage, dense output costs, source NP-hardness, encoded decision language and polynomial-time many-one classification are manuscript/background arguments. The Python dynamic program is independently checked but is not extracted from Lean. None of these outside-target points is silently turned into a premise of a completed Lean theorem.

The standard-library checker optimizes over the full position grid and concrete permitted pair-projection edges. It passes 250 duplicate-slot comparisons using two cost schemes, 60 prescribed-star cases, and 20 reductions. Reduction cases independently check strict minimizing center, unique optimal pair paths and the exact full-grid offset identity. This is finite regression evidence alongside the all-input Lean proofs, not a substitute for them. The source audit enforces original headers, model/proof-only repair, exact pins, all current Lean hashes, no admissions in Solution/library, independent copied definitions and v0.4 metadata. The deterministic archive verifier checks its member set and every member byte.

The exact decomposition requires additive column costs. Affine gap openings can cross slot boundaries, so a separate boundary-state formulation is needed there. The metric theorem requires triangle inequalities on letters and gaps. Neither a better global approximation factor nor an all-measure guarantee is claimed.

## Assessment and further work

The literal historical metric estimated-path question is answered in the verified published literature. The complete unpublished exact prescribed-star optimization and unique-center one-slot result remain **Claimed**; the completed machine artifact is **Verified**. A formalization boundary alone does not make that mathematical answer Partial. Further research could examine affine-gap boundary states, restricted insertion languages admitting faster exact slot optimization, or certified adaptive selection of slots; no unproved improvement is included in the present claim.

## Independent integration replay

The coordinating replay in batch 3663 passes all 13 original targets, the enforcing
457-declaration audit, the raw/new gadget `rfl` bridge, all four proof routes, and
both actual Comparator kernels. Raw Git bytes were independently compared with
every original-source and configuration receipt. All six primary source hashes
match their recorded copies. The exact checker passes all 330 cases. The complete
four-page manuscript was visually inspected, together with the original Carrillo
question on p. 1081 and published Gusfield pp. 145–146. The source review confirms
the metric literature answer and retains Claimed for the own exact refinement
extension. Root logs are in `checks/runtime/root-*.txt`; no Lean source changed
after the replay.
