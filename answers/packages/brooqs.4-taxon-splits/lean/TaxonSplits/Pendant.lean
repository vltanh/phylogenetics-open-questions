module

public import TaxonSplits.Distance

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

lemma offset_bound (s : Split n) (i : Fin n) :
    -(((n-2).choose 2 : ℝ)/3) ≤ leafOffset s i := by
  obtain ⟨ha,hb,hh⟩ := counts s
  have ha' := Nat.choose_le_choose 2 (show s.val.card ≤ n-2 by omega)
  have hb' := Nat.choose_le_choose 2 (show (opposite s).card ≤ n-2 by omega)
  have hu := (Nat.cast_le (α := ℝ)).mpr ha'
  have hv := (Nat.cast_le (α := ℝ)).mpr hb'
  unfold leafOffset
  split <;> linarith

lemma tree_offset (T : Display n) (hv : ValidDisplay T) (i : Fin n) :
    -(((n-2).choose 2 : ℝ)/3) * (1 + defect T T.splits) ≤
      ∑ s ∈ T.splits, T.deficit s * leafOffset s i := by
  have h : (∑ s ∈ T.splits, T.deficit s) ≤ 1 + defect T T.splits := by
    unfold defect
    linarith [(defect_bounds T hv _ (Subset.refl _)).1]
  apply (mul_le_mul_of_nonpos_left h (by exact neg_nonpos.mpr (by positivity) :
    -(((n-2).choose 2 : ℝ)/3) ≤ 0)).trans
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (offset_bound s i) (hv.1 s hs).1.le

variable {z : ℕ} {tree : Fin z → Display n} {w : Fin z → ℝ}

lemma pendant_bound (hw : ∀ k, 0 ≤ w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (i : Fin n) :
    ((n-2).choose 2 : ℝ) - productError tree w ≤ 2 * pendant tree w i := by
  have e := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_left
    (tree_offset _ (ht k) i) (hw k)
  simp only [mul_left_comm (w _) (-_ : ℝ),mul_add,mul_one,← mul_sum,← sum_mul,sum_add_distrib,h] at e
  unfold productError pendant
  simp only [mul_left_comm (w _) 2,← mul_sum]
  linarith

lemma weight_upper (hw : ∀ k, 0 ≤ w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (s : Split n) :
    weight tree w s ≤ ((n-2).choose 2 : ℝ) := by
  obtain ⟨ha,hb,hh⟩ := counts s
  have he : κ n ≤ ((n-2).choose 2 : ℝ) := by
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    rw [κ,Nat.cast_choose_two,Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    nlinarith
  refine le_trans ?_ he
  refine mul_le_of_le_one_right (by unfold κ; positivity) ?_
  apply le_trans _ h.le
  apply sum_le_sum
  intro k _
  split
  next hk => exact mul_le_of_le_one_right (hw k) ((ht k).1 s hk).2.le
  exact hw k

/-- `thm:circular` Signal separation suffices for nonnegative pendant coefficients. -/
theorem pendant_safe {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1) (ht : ∀ k, ValidDisplay (tree k))
    (hs : ∀ s, 0 < weight tree w s → productError tree w ≤ weight tree w s)
    (i : Fin n) : 0 ≤ pendant tree w i := by
  have hn := fun k => (hw k).le
  by_cases he : ∃ s, 0 < weight tree w s
  · obtain ⟨s,he⟩ := he
    linarith [pendant_bound hn h ht i,hs s he,weight_upper hn h ht s]
  have hzero (k : Fin z) : (tree k).splits = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun s hk => he ⟨s,(weight_iff _ _ hw ht s).mpr ⟨k,hk⟩⟩
  simp [pendant,hzero]
  positivity

end TaxonSplitsProof
