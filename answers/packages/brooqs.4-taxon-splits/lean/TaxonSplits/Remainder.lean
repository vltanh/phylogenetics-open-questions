module

public import TaxonSplits.Quartets
public import TaxonSplits.Framework

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

lemma defect_bounds (T : Display n) (hv : ValidDisplay T) (A : Finset (Split n))
    (ha : A ⊆ T.splits) :
    let r := ∏ s ∈ A, (1 - T.deficit s)
    0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ defect T A ∧ 2 * defect T A ≤ (∑ s ∈ A, T.deficit s)^2 := by
  induction A using Finset.induction_on with
  | empty => norm_num [defect]
  | @insert u a hu ih =>
    obtain ⟨hp,hq,hr,hs⟩ := ih (Subset.trans (subset_insert _ _) ha)
    obtain ⟨hz,hl⟩ := hv.1 u (ha (mem_insert_self _ _))
    simp only [defect,sum_insert hu,prod_insert hu] at hp hq hr hs ⊢
    refine ⟨mul_nonneg (by linarith) hp,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    nlinarith [mul_nonneg hz.le hr]

lemma defect_mono (T : Display n) (hv : ValidDisplay T) {A B : Finset (Split n)}
    (ha : A ⊆ B) (hb : B ⊆ T.splits) : defect T A ≤ defect T B := by
  induction B using Finset.induction_on generalizing A with
  | empty => rw [subset_empty.mp ha]
  | @insert u b hu ih =>
    have hb' := Subset.trans (subset_insert u b) hb
    have hz := (hv.1 u (hb (mem_insert_self _ _))).1
    by_cases h : u ∈ A
    · have hs : A.erase u ⊆ b := by
        intro v hv
        exact (mem_insert.mp (ha (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
      have hle : ∏ s ∈ b, (1 - T.deficit s) ≤ ∏ s ∈ A.erase u, (1 - T.deficit s) := by
        have hh := defect_bounds T hv (b \ A.erase u) ((sdiff_subset).trans hb')
        have hp := (defect_bounds T hv (A.erase u) (hs.trans hb')).1
        rw [← prod_sdiff hs]
        exact mul_le_of_le_one_left hp hh.2.1
      have hh := ih hs hb'
      have hne : u ∉ A.erase u := notMem_erase _ _
      nth_rw 1 [← insert_erase h]
      simp only [defect,sum_insert hu,prod_insert hu,sum_insert hne,prod_insert hne] at hh ⊢
      nlinarith
    have hs : A ⊆ b := by
      intro v hv'
      exact (mem_insert.mp (ha hv')).resolve_left (fun he => h (he ▸ hv'))
    have hq := (defect_bounds T hv b hb').2.1
    have hh := ih hs hb'
    simp only [defect,sum_insert hu,prod_insert hu] at hh ⊢
    nlinarith

def local_linear (T : Display n) (i j k l : Fin n) : ℝ :=
  1/3 + ∑ s ∈ T.splits, T.deficit s * contribution s i j k l

lemma quartet_error (T : Display n) (hv : ValidDisplay T)
    (h : i ≠ j) (hk : k ∈ other i j) (hl : l ∈ other i j) (hkl : k ≠ l) :
    |quartetTree T i j k l - local_linear T i j k l| ≤ 2 * defect T T.splits / 3 := by
  let A := T.splits.filter (fun s => active s i j k l)
  have hs : A ⊆ T.splits := filter_subset _ _
  have he : local_linear T i j k l = 1/3 + ∑ s ∈ A, T.deficit s *
      (if splitType s i j then (2:ℝ)/3 else -1/3) := by
    unfold local_linear A
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro s _
    unfold contribution
    split <;> simp_all only [mul_zero]
  have hp := (defect_bounds T hv A hs).2.2.1
  have hm := defect_mono T hv hs (Subset.refl _)
  let z := ∏ s ∈ A, (1 - T.deficit s)
  have hd : defect T A = (∑ s ∈ A, T.deficit s) - 1 + z := rfl
  change |(if ∃ s ∈ A, splitType s i j then 1 - 2*z/3 else z/3) - _| ≤ _
  rw [he]
  split
  · rename_i hmaj
    obtain ⟨s,hsa,hsi⟩ := hmaj
    have hh (t) (ht : t ∈ A) : splitType t i j :=
      coherent h hk hl hkl (hv.2 _ (hs hsa) _ (hs ht))
        (mem_filter.mp hsa).2 (mem_filter.mp ht).2 hsi
    rw [sum_congr rfl (show ∀ t ∈ A, T.deficit t * (if splitType t i j then (2:ℝ)/3 else -1/3)
      = T.deficit t * (2/3) from fun t ht => by rw [ite_eq_left (hh t ht)]),← sum_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rename_i hmin
  have hp' (t) (ht : t ∈ A) : ¬splitType t i j := fun h => hmin ⟨t,ht,h⟩
  rw [sum_congr rfl (show ∀ t ∈ A, T.deficit t * (if splitType t i j then (2:ℝ)/3 else -1/3)
    = T.deficit t * (-1/3) from fun t ht => by rw [ite_eq_right (hp' t ht)]),← sum_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TaxonSplitsProof
