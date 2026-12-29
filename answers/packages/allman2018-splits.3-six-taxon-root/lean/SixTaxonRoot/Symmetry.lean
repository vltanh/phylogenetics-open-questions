module

public import SixTaxonRoot.PoolDefs
public import SixTaxonRoot.Tables

@[expose] public section
namespace SixTaxonRoot
open Finset

set_option maxHeartbeats 900000
set_option maxRecDepth 100000

lemma mask_14 : conditionalVector 14 = conditionalVector 13 := by
  rw [table_13]
  decide +kernel

lemma mask_11 : conditionalVector 11 = conditionalVector 7 := by
  rw [table_7]
  decide +kernel

lemma mask_35 : conditionalVector 35 = conditionalVector 19 := by
  rw [table_19]
  decide +kernel

lemma mask_24 : conditionalVector 24 = conditionalVector 20 := by
  rw [table_20]
  decide +kernel

lemma mask_36 : conditionalVector 36 = conditionalVector 20 := by
  rw [table_20]
  decide +kernel

lemma mask_40 : conditionalVector 40 = conditionalVector 20 := by
  rw [table_20]
  decide +kernel

lemma mask_18 : conditionalVector 18 = conditionalVector 17 := by
  rw [table_17]
  decide +kernel

lemma mask_33 : conditionalVector 33 = conditionalVector 17 := by
  rw [table_17]
  decide +kernel

lemma mask_34 : conditionalVector 34 = conditionalVector 17 := by
  rw [table_17]
  decide +kernel

lemma mask_6 : conditionalVector 6 = conditionalVector 5 := by
  rw [table_5]
  decide +kernel

lemma mask_9 : conditionalVector 9 = conditionalVector 5 := by
  rw [table_5]
  decide +kernel

lemma mask_10 : conditionalVector 10 = conditionalVector 5 := by
  rw [table_5]
  decide +kernel

lemma mask_tables : ∀ i : Fin 3,
    (∀ u ∈ triples i, conditionalVector u =
      conditionalVector (if i = 0 then 13 else if i = 1 then 7 else 19)) ∧
    (∀ u ∈ acrossPairs i, conditionalVector u =
      conditionalVector (if i = 0 then 20 else if i = 1 then 17 else 5)) := by
  intro i
  fin_cases i <;> simp [triples, acrossPairs,
    mask_14, mask_11, mask_35, mask_24, mask_36, mask_40,
    mask_18, mask_33, mask_34, mask_6, mask_9, mask_10]

lemma same_table {a b : ℕ} (he : conditionalVector a = conditionalVector b)
    (x y z w : ℝ) : splitProbability a x y z w = splitProbability b x y z w := by
  unfold splitProbability
  rw [he]

theorem pooled_probabilities (x y z w : ℝ) (i : Fin 3) :
    splitProbability (pairMask i) x y z w = (canonicalData x y z w).cherry i ∧
    (∀ u ∈ triples i, splitProbability u x y z w = (canonicalData x y z w).triple i) ∧
    (∀ u ∈ acrossPairs i, splitProbability u x y z w = (canonicalData x y z w).across i) := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> rfl
  · intro u hu
    rw [same_table ((mask_tables i).1 u hu)]
    fin_cases i <;> rfl
  · intro u hu
    rw [same_table ((mask_tables i).2 u hu)]
    fin_cases i <;> rfl

end SixTaxonRoot
