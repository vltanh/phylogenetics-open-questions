module

public import LogDetAnomalies.Edge

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem mean_estimate {E I : Type*} [DecidableEq E] [Fintype I]
    (a b : E → ℝ) (e : E) (s O R u l : ℝ)
    (hs : 0 < s) (hu : 0 < u) (hlow : 0 < l)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (V : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup) :
    let ref := O + hitMass w A V e * (stage s u (a e) (b e) O - O)
    ref ≤ meanValue a b (boost e u l) s O w A V ∧
      meanValue a b (boost e u l) s O w A V ≤ ref + l*R := by
  let v (i : I) := if e ∈ A i ∧ e ∈ V i then stage s u (a e) (b e) O else O
  have hsum : (∑ i, w i * v i) = O + hitMass w A V e * (stage s u (a e) (b e) O - O) := by
    calc
      _ = ∑ i, (w i * O + (if e ∈ A i ∧ e ∈ V i then w i else 0) *
          (stage s u (a e) (b e) O - O)) := by
        apply sum_congr rfl
        intro i _
        unfold v
        split <;> ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw.2, one_mul]; rfl
  have he (i : I) := path_estimate a b e s O R u l hs hu hlow hO hR 0 le_rfl
    (V i) (A i) (hl i) (hn i)
  dsimp only
  rw [← hsum]
  constructor
  · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i).1 (hw.1 i))
  · calc
      _ ≤ ∑ i, w i * (v i + l*(R-0)) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he i).2 (hw.1 i))
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul, sub_zero]

theorem mean_positive {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (V : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) :
    0 < meanValue a b k s O w A V := by
  have le : (∑ i, w i * O) ≤ meanValue a b k s O w A V :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (path_bounds a b k s O R hs hk hO hR 0 le_rfl (V i) (A i) (hl i)).1 (hw.1 i))
  rw [← sum_mul, hw.2, one_mul] at le
  exact hO.trans_le le

theorem mean_order {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i))
    (sub : ∀ i, 0 < w i → ∀ e ∈ A i, e ∈ C i → e ∈ B i) :
    populationLogDet (meanValue a b k s O w A B) ≤
      populationLogDet (meanValue a b k s O w A C) := by
  have hb := mean_positive a b k s O R hs hk hO hR w hw A B hl
  have hc := mean_positive a b k s O R hs hk hO hR w hw A C hl
  rw [jc_logdet _ hb, jc_logdet _ hc, ← not_lt, jc_order_iff hb hc, not_lt]
  apply sum_le_sum
  intro i _
  rcases (hw.1 i).eq_or_lt with h|h
  · rw [← h, zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (path_comparison a b k s O R hs hk hO hR 0 le_rfl _ _ _ (hl i) (sub i h)) h.le

theorem edge_reversal {E I : Type*} [DecidableEq E] [Fintype I]
    (a b : E → ℝ) (e : E) (s O R : ℝ) (hs : 0 < s)
    (ha : 0 ≤ a e) (hab : a e < b e) (hbr : b e ≤ R)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w) (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup)
    (gap : hitMass w A B e < hitMass w A C e) :
    ∃ k : E → ℝ, (∀ f, 0 < k f) ∧
      populationLogDet (meanValue a b k s O w A C) <
      populationLogDet (meanValue a b k s O w A B) := by
  have hR0 : 0 < R := (ha.trans_lt hab).trans_le hbr
  have hdec := Real.exp_le_exp.mpr (show -s*R ≤ -s*b e by nlinarith)
  have pos := (stage_bounds hs (by norm_num : (0:ℝ)<1) ha hab hO.le (hR.trans hdec)).1
  let l := (hitMass w A C e - hitMass w A B e) * (stage s 1 (a e) (b e) O - O) / (2*R)
  have hl0 : 0 < l := div_pos (mul_pos (sub_pos.mpr gap) (sub_pos.mpr pos)) (by positivity)
  have hmul : l*(2*R) = (hitMass w A C e - hitMass w A B e) *
      (stage s 1 (a e) (b e) O - O) :=
    div_mul_cancel₀ _ (by positivity)
  have hk (f : E) : 0 < boost e 1 l f := by unfold boost; split <;> positivity
  refine ⟨boost e 1 l, hk, ?_⟩
  have hb := mean_positive a b _ s O R hs hk hO hR w hw A B hl
  have hc := mean_positive a b _ s O R hs hk hO hR w hw A C hl
  rw [jc_logdet _ hb, jc_logdet _ hc, jc_order_iff hb hc]
  have h1 := (mean_estimate a b e s O R 1 l hs (by norm_num) hl0 hO hR w hw A B hl hn).2
  have h2 := (mean_estimate a b e s O R 1 l hs (by norm_num) hl0 hO hR w hw A C hl hn).1
  linarith [mul_pos hl0 hR0]

end LogDetAnomalies
