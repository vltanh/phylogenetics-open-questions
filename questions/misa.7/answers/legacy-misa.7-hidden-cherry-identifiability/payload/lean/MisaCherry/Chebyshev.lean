import MisaCherry.Defs

/-!
Source-reviewed draft helper for MISA. Not compiled.
An elementary Rolle induction for nonnegative slopes. Repeated slopes and zero weights
are allowed: the conclusion concerns the function, not coefficient identifiability.
-/
namespace MisaCherry.Chebyshev

open Set
open scoped BigOperators

theorem base_pos (a z : ℝ) (ha : 0 ≤ a) (hz : 0 < z) : 0 < 1 + a * z := by
  have := mul_nonneg ha hz.le
  linarith

theorem normalized_term_deriv (w a b z : ℝ) (k : ℕ)
    (hb : 0 ≤ b) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => w * (1 + a * t) ^ (k + 1) /
        (1 + b * t) ^ (k + 1))
      (w * (k + 1 : ℕ) * (a - b) * (1 + a * z) ^ k /
        (1 + b * z) ^ (k + 2)) z := by
  have ha' : HasDerivAt (fun t : ℝ => 1 + a * t) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add 1
  have hb' : HasDerivAt (fun t : ℝ => 1 + b * t) b z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_add 1
  have hd : 1 + b * z ≠ 0 := (base_pos b z hb hz).ne'
  convert ((ha'.fun_pow (k + 1)).const_mul w).div
    (hb'.fun_pow (k + 1)) (pow_ne_zero _ hd) using 1
  simp only [Nat.add_sub_cancel, pow_add, pow_one, pow_two]
  field_simp [hd] <;> ring

theorem normalized_profile_deriv {n : ℕ} (w a : Fin (n + 1) → ℝ)
    (k : ℕ) (z : ℝ) (ha : 0 ≤ a 0) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => profile w a (k + 1) t / (1 + a 0 * t) ^ (k + 1))
      (profile (fun i : Fin n => w i.succ * (k + 1 : ℕ) * (a i.succ - a 0))
          (fun i : Fin n => a i.succ) k z / (1 + a 0 * z) ^ (k + 2)) z := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun i _ => normalized_term_deriv (w i) (a i) (a 0) z k ha hz)
  convert h using 1
  · funext t
    simp only [profile, Finset.sum_div]
  · rw [Fin.sum_univ_succ]
    simp [profile, Finset.sum_div]

/-- An n-term translated-power sum that vanishes at n ordered positive points is
identically zero on the positive half-line. This is a weak Chebyshev-system property;
it remains true with repeated slopes, zero weights, and any natural exponent. -/
theorem sampled_zero : ∀ (n k : ℕ) (w a : Fin n → ℝ),
    (∀ i, 0 ≤ a i) → ∀ (x : Fin n → ℝ), StrictMono x →
    (∀ i, 0 < x i) → (∀ i, profile w a k (x i) = 0) →
    ∀ t : ℝ, 0 < t → profile w a k t = 0 := by
  intro n
  induction n with
  | zero =>
      intro k w a ha x hx hpos hzero t ht
      simp [profile]
  | succ n ih =>
      intro k w a ha x hx hpos hzero t ht
      cases k with
      | zero =>
          simpa [profile] using hzero 0
      | succ k =>
          let v : Fin n → ℝ := fun i => w i.succ * (k + 1 : ℕ) * (a i.succ - a 0)
          let b : Fin n → ℝ := fun i => a i.succ
          let q : ℝ → ℝ := fun z => profile w a (k + 1) z / (1 + a 0 * z) ^ (k + 1)
          have hd : ∀ z : ℝ, 0 < z →
              HasDerivAt q (profile v b k z / (1 + a 0 * z) ^ (k + 2)) z := by
            intro z hz
            exact normalized_profile_deriv w a k z (ha 0) hz
          have hqzero : ∀ i, q (x i) = 0 := by
            intro i
            dsimp [q]
            rw [hzero i, zero_div]
          have hr : ∀ i : Fin n, ∃ z : ℝ,
              z ∈ Ioo (x i.castSucc) (x i.succ) ∧ profile v b k z = 0 := by
            intro i
            have hab : x i.castSucc < x i.succ := hx i.castSucc_lt_succ
            have hc : ContinuousOn q (Icc (x i.castSucc) (x i.succ)) := by
              intro z hz
              exact (hd z ((hpos i.castSucc).trans_le hz.1)).continuousAt.continuousWithinAt
            obtain ⟨z, hz, hdz⟩ := exists_hasDerivAt_eq_zero hab hc
              ((hqzero i.castSucc).trans (hqzero i.succ).symm)
              (fun z hz => hd z ((hpos i.castSucc).trans hz.1))
            refine ⟨z, hz, ?_⟩
            have hn : (1 + a 0 * z) ^ (k + 2) ≠ 0 :=
              pow_ne_zero _ (base_pos (a 0) z (ha 0) ((hpos i.castSucc).trans hz.1)).ne'
            simpa only [div_eq_zero_iff, hn, or_false] using hdz
          choose y hy using hr
          have hypos : ∀ i, 0 < y i := fun i => (hpos i.castSucc).trans (hy i).1.1
          have hymono : StrictMono y := by
            intro i j hij
            have hmid : x i.succ ≤ x j.castSucc := by
              apply hx.monotone
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_iff.mpr hij
            exact (hy i).1.2.trans_le hmid |>.trans (hy j).1.1
          have hg : ∀ z : ℝ, 0 < z → profile v b k z = 0 :=
            ih k v b (fun i => ha i.succ) y hymono hypos (fun i => (hy i).2)
          have hdiff : DifferentiableOn ℝ q (Ioi 0) := by
            intro z hz
            exact (hd z hz).differentiableAt.differentiableWithinAt
          have hderivzero : (Ioi 0).EqOn (deriv q) 0 := by
            intro z hz
            simpa [hg z hz] using (hd z hz).deriv
          have heq : q t = q (x 0) :=
            isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hderivzero ht (hpos 0)
          have hqt : q t = 0 := heq.trans (hqzero 0)
          have hn : (1 + a 0 * t) ^ (k + 1) ≠ 0 :=
            pow_ne_zero _ (base_pos (a 0) t (ha 0) ht).ne'
          simpa only [q, div_eq_zero_iff, hn, or_false] using hqt

end MisaCherry.Chebyshev
