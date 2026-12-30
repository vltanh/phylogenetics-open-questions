module

public import CircularValidation.Dual

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma crossing_distinct {B C : Fin n → Prop} (h : paired B t)
    (k : side C t.a t.e t.c t.b) : t.distinct := by
  unfold Quartet.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil,not_false_eq_true,
    and_true]
  unfold paired side at *
  rcases h with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;>
    rcases k with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> grind

/-- `thm:conflict` Incompatible positive isolation scores bound a quartet gap without any order assumption. -/
theorem Proof.isolation_conflict {n : ℕ} (d : Distance n) (o : isDissimilarity d)
    (B C : Fin n → Prop) (t : Quartet n) (b : paired B t) (c : side C t.a t.e t.c t.b) :
    t.distinct ∧ 2 * min (isolation d B) (isolation d C) ≤ gap d t := by
  refine ⟨crossing_distinct b c,?_⟩
  have j := contrast_le_iso d b
  have k := contrast_le_iso (d := d) (t := ⟨t.a,t.e,t.c,t.b⟩) (B := C) c
  change isolation d C ≤ max 0 (max (d t.a t.c + d t.e t.b - (d t.a t.e + d t.c t.b))
    (d t.a t.b + d t.e t.c - (d t.a t.e + d t.c t.b))) / 2 at k
  rw [o.1 t.e t.b,o.1 t.c t.b,o.1 t.e t.c] at k
  change isolation d C ≤ max 0 (max (diagonal d t - thirdSum d t)
    (firstSum d t - thirdSum d t)) / 2 at k
  unfold contrast at j
  by_cases x : 0 < min (isolation d B) (isolation d C)
  · have l := lt_min_iff.mp x
    have y := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp (l.1.trans_le j)
    have z := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mp (l.2.trans_le k)
    simp only [zero_mul,lt_max_iff,lt_self_iff_false,false_or,sub_pos] at y z
    have r : firstSum d t ≤ diagonal d t ∧ thirdSum d t ≤ diagonal d t := by
      rcases y with y|y <;> rcases z with z|z <;> constructor <;> linarith
    rw [diag_top r.1 r.2]
    rw [max_eq_left (sub_le_sub_right r.2 _),max_eq_right (sub_nonneg.mpr r.1)] at j
    rw [max_eq_left (sub_le_sub_right r.1 _),max_eq_right (sub_nonneg.mpr r.2)] at k
    exact le_min (by linarith [min_le_left (isolation d B) (isolation d C)])
      (by linarith [min_le_right (isolation d B) (isolation d C)])
  linarith [gap_nn d t]

/-- `thm:residual` A dual lower bound on residual loss tests order compatibility. -/
theorem Proof.residual_test {n : ℕ} (d o g z : Distance n) (ε : ℝ) (h : within ε o d)
    (a : circular d) (b : dualFeasible z) :
    squareLoss g o - dualGap o g z ≤ (chords n).card * ε^2 := by
  have x := dual_nn b a o
  have e : within ε d o := fun i j => (abs_sub_comm _ _).trans_le (h i j)
  rw [dual_expand] at x ⊢
  linarith [e.loss]

end
end CircularValidation
