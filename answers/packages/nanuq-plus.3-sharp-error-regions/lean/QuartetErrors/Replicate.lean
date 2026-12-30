module

public import QuartetErrors.RepDefs

@[expose] public section

namespace QuartetErrors
open Panels

private lemma bounds {x : Vec} {t : Fin 3} (hp : Prob x) (hm : ∀ j, x j ≤ x t)
    (i : Fin 3) : 1 ≤ 3 * x t ∧ x i ≤ 1 ∧ (t ≠ i → 2 * x i ≤ 1) := by
  have h := hp.2
  unfold total at h
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  refine ⟨by linarith [hm 0, hm 1, hm 2], ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · intro he
    have hh := hm i
    fin_cases t <;> fin_cases i <;> simp at he hh ⊢ <;> linarith

theorem directional_calibration {n : ℕ} (v : Panels n) (hv : v.Valid) (i : Fin 3) :
    v.p i = v.q i + v.misses i - v.spurious i ∧
    0 ≤ v.misses i ∧ 0 ≤ v.spurious i ∧
    3 * v.misses i ≤ 2 * v.p i ∧
    2 * v.misses i + 3 * v.spurious i ≤ 6 * v.d i := by
  unfold Panels.Valid at hv
  obtain ⟨hw, _, hh⟩ := hv
  unfold p q misses spurious d mix
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split <;> ring
  · refine Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ?_
    split
    · exact sub_nonneg.mpr (bounds (hh k).1 (hh k).2 i).2.1
    · exact le_rfl
  · refine Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ?_
    split
    · exact le_rfl
    · exact (hh k).1.1 i
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm 3, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hw k)
    have ha := (bounds (hh k).1 (hh k).2 i).1
    split
    · rename_i he
      rw [he] at ha
      linarith
    · simp
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm 2, mul_left_comm 3, mul_left_comm 6, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw k)
    obtain ⟨ha, hb, hc⟩ := bounds (hh k).1 (hh k).2 i
    split
    · rename_i he
      rw [he] at ha
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    · rename_i he
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc he)) ((hh k).1.1 i)]

theorem calibrated_caps {n : ℕ} (v : Panels n) (hv : v.Valid) (i : Fin 3)
    {L U : ℝ} (hl : L ≤ v.q i) (hu : v.d i ≤ U) :
    L - 2 * U ≤ v.p i ∧ v.p i ≤ v.q i + 3 * U ∧
    (2 * U ≤ L → (L + 3 * U) * v.misses i ≤ 3 * U * v.p i) := by
  obtain ⟨h, ha, hb, _, hd⟩ := directional_calibration v hv i
  refine ⟨by linarith, by linarith, ?_⟩
  intro hL
  have hu0 : 0 ≤ U := by linarith
  rw [h]
  nlinarith only [mul_le_mul_of_nonneg_left (show 2 * v.misses i +
    3 * v.spurious i ≤ 6 * U by linarith) (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_right hL hb, mul_le_mul_of_nonneg_left hl hu0]

private lemma dispersion {x : Vec} {t : Fin 3} (hp : Prob x) (hm : ∀ j, x j ≤ x t) :
    let z := x 0 * (1 - x 0) + x 1 * (1 - x 1) + x 2 * (1 - x 2)
    1 - x t ≤ z ∧ z ≤ 2 * (1 - x t) := by
  have hs := hp.2
  unfold total at hs
  have hi (i : Fin 3) := mul_le_mul_of_nonneg_left (hm i) (hp.1 i)
  dsimp
  constructor
  · nlinarith only [hs, hi 0, hi 1, hi 2, congrArg (fun y => y * x t) hs]
  · have ht : x t ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      fin_cases t <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    nlinarith only [hs, ht, sq_nonneg (1 - x t)]

theorem total_calibration {n : ℕ} (v : Panels n) (hv : v.Valid) :
    v.err ≤ total v.d ∧ total v.d ≤ 2 * v.err := by
  simp only [Panels.err, total, Panels.d, Panels.mix, ← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dispersion (hv.2.2 k).1 (hv.2.2 k).2).1 (hv.1 k)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add, ← mul_add, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (dispersion (hv.2.2 k).1 (hv.2.2 k).2).2 (hv.1 k)

theorem max_disagreement {n : ℕ} (v : Panels n) (hv : v.Valid) :
    total v.d ≤ 2 / 3 := by
  simp only [total, Panels.d, Panels.mix, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ k, v.w k * (2 / 3) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hv.1 k)
      have hs := (hv.2.2 k).1.2
      unfold total at hs
      nlinarith only [hs, sq_nonneg (v.x k 0 - 1 / 3), sq_nonneg (v.x k 1 - 1 / 3),
        sq_nonneg (v.x k 2 - 1 / 3)]
    _ = _ := by rw [← Finset.sum_mul, hv.2.1, one_mul]

theorem box_intersection (l u : Vec) (b : ℝ) :
    boxFits l u b ↔ ∃ s, 0 ≤ s ∧ s ≤ b ∧ ∀ i, l i ≤ spoke s i ∧ spoke s i ≤ u i := by
  unfold boxFits
  constructor
  · intro h
    refine ⟨max 0 (max ((1 - u 0) / 2) (max (l 1) (l 2))), le_max_left _ _, ?_, ?_⟩
    · exact h.trans (min_le_left _ _)
    · generalize hs : max 0 (max ((1 - u 0) / 2) (max (l 1) (l 2))) = s at *
      have hl : max 0 (max ((1 - u 0) / 2) (max (l 1) (l 2))) ≤ s := hs.le
      simp only [le_min_iff] at h
      simp only [max_le_iff] at hl
      intro i
      fin_cases i <;> simp [spoke] <;> constructor <;> linarith
  · rintro ⟨s, hs, hb, hi⟩
    have a := hi 0
    have c := hi 1
    have e := hi 2
    simp [spoke] at a c e
    apply le_trans (b := s) <;> simp only [max_le_iff, le_min_iff] <;>
      repeat' first | constructor | linarith


theorem calibrated_screen {n : ℕ} (v : Panels n) (hv : v.Valid)
    (qhat dhat : Vec) (r : ℝ)
    (hl : ∀ i, qhat i - 2 * dhat i - 3 * r / 2 ≤ v.q i - 2 * v.d i)
    (hu : ∀ i, v.q i + 3 * v.d i ≤ qhat i + 3 * dhat i + 2 * r)
    {s b : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) (hp : v.p = spoke s) :
    boxFits (fun i => qhat i - 2 * dhat i - 3 * r / 2)
      (fun i => qhat i + 3 * dhat i + 2 * r) b := by
  refine (box_intersection _ _ _).mpr ⟨s, hs, hb, ?_⟩
  intro i
  rw [← hp]
  obtain ⟨h1, h2, _⟩ := calibrated_caps v hv i (le_refl _) (le_refl _)
  exact ⟨(hl i).trans h1, h2.trans (hu i)⟩

theorem calibrated_star {n : ℕ} (v : Panels n) (hv : v.Valid)
    (qhat dhat : Vec) (r : ℝ)
    (hl : ∀ i, qhat i - 2 * dhat i - 3 * r / 2 ≤ v.q i - 2 * v.d i)
    (hu : ∀ i, v.q i + 3 * v.d i ≤ qhat i + 3 * dhat i + 2 * r)
    (hp : v.p = uniform) (i : Fin 3) :
    qhat i - 2 * dhat i - 3 * r / 2 ≤ 1 / 3 ∧
    1 / 3 ≤ qhat i + 3 * dhat i + 2 * r := by
  obtain ⟨h1, h2, _⟩ := calibrated_caps v hv i (le_refl _) (le_refl _)
  rw [hp] at h1 h2
  exact ⟨(hl i).trans h1, h2.trans (hu i)⟩

theorem rational_radius {n k m : ℕ} {r δ : ℝ} (hr : (k : ℝ) ≤ 2 * n * r ^ 2)
    (hd : (m : ℝ) ≤ δ * 2 ^ k) :
    (m : ℝ) * Real.exp (-2 * n * r ^ 2) ≤ δ := by
  have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hk : (2 : ℝ) ^ k ≤ Real.exp (2 * n * r ^ 2) := by
    apply (pow_le_pow_left₀ (by norm_num) hh k).trans
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.mpr hr
  rw [show -2 * (n : ℝ) * r ^ 2 = -(2 * n * r ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  refine hd.trans (mul_le_mul_of_nonneg_left hk ?_)
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg m).trans hd) (by positivity)

theorem indistinguishable_panels :
    panelA.Valid ∧ panelB.Valid ∧ panelA.Strict ∧ panelB.Strict ∧
    panelA.joint = panelB.joint ∧ panelA.err = 1 / 8 ∧ panelB.err = 21 / 164 ∧
    panelA.p = ![1 / 4, 1 / 4, 1 / 2] ∧ panelB.p = ![8 / 41, 25 / 82, 1 / 2] ∧
    TreePoint panelA.p ∧ ¬ CutPoint panelB.p := by
  have pa : panelA.p = ![1 / 4, 1 / 4, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [Panels.p, mix, panelA, Fin.sum_univ_succ]
  have pb : panelB.p = ![8 / 41, 25 / 82, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [Panels.p, mix, panelB, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, pa, pb, ?_, ?_⟩
  · norm_num [Valid, panelA, Fin.forall_fin_succ, Fin.sum_univ_succ, Prob, total]
  · norm_num [Valid, panelB, Fin.forall_fin_succ, Fin.sum_univ_succ, Prob, total]
  · norm_num [Strict, panelA, Fin.forall_fin_succ]
  · norm_num [Strict, panelB, Fin.forall_fin_succ]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Panels.joint, mix, panelA, panelB, Fin.sum_univ_succ]
  · norm_num [Panels.err, mix, panelA, Fin.sum_univ_succ]
  · norm_num [Panels.err, mix, panelB, Fin.sum_univ_succ]
  · rw [pa]
    refine ⟨?_, 2, ?_⟩ <;> norm_num [Prob, total, OnRay, OnLine, Fin.forall_fin_succ]
  · rw [pb]
    rintro ⟨_, k, hk⟩
    fin_cases k <;> norm_num [OnLine] at hk

end QuartetErrors
