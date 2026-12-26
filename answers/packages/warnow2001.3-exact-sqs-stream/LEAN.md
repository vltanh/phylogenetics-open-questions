# Lean correspondence and scope

The Lean project treats an edge as a two-element finite set. An edge rank is injective on valid edges and respects nondecreasing distance. A four-set is emitted when the other five edges of its four-clique are earlier in the order. A batch records a level and every four-set at that level. Level ranks are natural numbers and the first-failure score has an extra top element for no failure.

| Paper claim | Lean declarations |
| --- | --- |
| Lemma 1, the last edge and diameter | emits_iff_last, emits_once, emitted_diameter |
| Theorem 1, active set before and after a batch | before_batch, after_batch |
| Theorem 1, failure tie and final winner | all_fail_in_batch, sweep_winner |

sweep represents a batch as a single filter, equivalent to checking each quartet one at a time and stopping if no candidate remains. It runs on the supplied ordered complete batches. Lemma 1 provides the correspondence between those batches and the graph stream. Candidate display and inferred quartet ties are represented by a Boolean agreement table fixed on input. The runtime accounting, tree-query implementation and example families are treated in the paper and the Python checks. The source statistical theorem transfers by pointwise equality under its published hypotheses.

The Challenge preserves the original statement signatures. Lean, NanoDa and verified con-ron accepted all seven Solution targets. Their transitive dependencies use only `propext`, `Quot.sound` and `Classical.choice`.

The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, check code and draft formalization. The paper credits the original selection criterion and the clique and range-minimum work it uses.
