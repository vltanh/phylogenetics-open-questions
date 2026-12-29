import CorrelatedConcordance.Bridge

set_option autoImplicit false

namespace CorrelatedConcordance

theorem rising_positive (a : ℝ) (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
      rw [rising]
      exact mul_pos ih (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n))

theorem padd_nonnegative (p q : List ℝ) (hp : NonnegativeCoeffs p)
    (hq : NonnegativeCoeffs q) : NonnegativeCoeffs (padd p q) := by
  revert hp hq
  induction p generalizing q with
  | nil => intro hp hq; exact hq
  | cons a p ih =>
      intro hp hq
      cases q with
      | nil => exact hp
      | cons b q =>
          intro x hx
          simp only [padd, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact add_nonneg (hp a (by simp)) (hq b (by simp))
          · exact ih q (fun y hy => hp y (by simp [hy]))
              (fun y hy => hq y (by simp [hy])) x hx

theorem scale_nonnegative (a : ℝ) (p : List ℝ) (ha : 0 ≤ a)
    (hp : NonnegativeCoeffs p) : NonnegativeCoeffs (scale a p) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg ha (hp y hy)

theorem pmul_nonnegative (p q : List ℝ) (hp : NonnegativeCoeffs p)
    (hq : NonnegativeCoeffs q) : NonnegativeCoeffs (pmul p q) := by
  revert hp
  induction p with
  | nil => intro hp; simp [pmul, NonnegativeCoeffs]
  | cons a p ih =>
      intro hp
      apply padd_nonnegative
      · exact scale_nonnegative a q (hp a (by simp)) hq
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact ih (fun y hy => hp y (by simp [hy])) x hx

theorem tiltAt_nonnegative (p : List ℝ) (t : ℕ → ℝ) (n : ℕ)
    (hp : NonnegativeCoeffs p) (ht : ∀ k, 0 ≤ t k) :
    NonnegativeCoeffs (tiltAt p t n) := by
  revert hp
  induction p generalizing n with
  | nil => intro hp; simp [tiltAt, NonnegativeCoeffs]
  | cons a p ih =>
      intro hp
      intro x hx
      simp only [tiltAt, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact mul_nonneg (hp a (by simp)) (ht n)
      · exact ih (n + 1) (fun y hy => hp y (by simp [hy])) x hx

theorem choicePoly_nonnegative (fs : List Factor)
    (h : ∀ f ∈ fs, 0 ≤ f.1 ∧ 0 ≤ f.2) : NonnegativeCoeffs (choicePoly fs) := by
  revert h
  induction fs with
  | nil => intro h; simp [choicePoly, NonnegativeCoeffs]
  | cons f fs ih =>
      intro h
      rcases f with ⟨a, b⟩
      have hab := h (a, b) (by simp)
      have ht : NonnegativeCoeffs (choicePoly fs) :=
        ih (fun g hg => h g (by simp [hg]))
      apply padd_nonnegative
      · exact scale_nonnegative a _ hab.1 ht
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact scale_nonnegative b _ hab.2 ht x hx

theorem compiled_nonnegative (bs : List Block) (h : ∀ b ∈ bs, ValidBlock b) :
    NonnegativeCoeffs (compiled bs) := by
  revert h
  induction bs with
  | nil => intro h; simp [compiled, NonnegativeCoeffs]
  | cons b bs ih =>
      intro h
      have hb := h b (by simp)
      apply pmul_nonnegative
      · exact tiltAt_nonnegative _ _ 0 (choicePoly_nonnegative b.factors hb.2)
          (fun k => (rising_positive b.alpha hb.1 k).le)
      · exact ih (fun c hc => h c (by simp [hc]))

theorem coeff_nonnegative (p : List ℝ) (hp : NonnegativeCoeffs p) (n : ℕ) :
    0 ≤ coeff p n := by
  revert hp
  induction p generalizing n with
  | nil => intro hp; simp [coeff]
  | cons a p ih =>
      intro hp
      cases n with
      | zero => exact hp a (by simp)
      | succ n => exact ih n (fun x hx => hp x (by simp [hx]))

theorem clade_weight_nonnegative (cs ds : List Block)
    (hc : ∀ b ∈ cs, ValidBlock b) (hd : ∀ b ∈ ds, ValidBlock b)
    (A Z : ℝ) (hA : 0 < A) (hZ : 0 < Z) (a b : ℕ) :
    0 ≤ cladeWeight cs ds A Z a b := by
  exact div_nonneg (div_nonneg
    (mul_nonneg (coeff_nonnegative _ (compiled_nonnegative cs hc) a)
      (coeff_nonnegative _ (compiled_nonnegative ds hd) b))
    (rising_positive A hA (a + b)).le) hZ.le

theorem weight_eq_sum (p : List ℝ) (f : ℕ → ℝ) :
    weight p f = ∑ i ∈ Finset.range p.length, coeff p i * f i := by
  induction p generalizing f with
  | nil => simp [weight]
  | cons a p ih =>
      simp only [weight, List.length_cons, Finset.sum_range_succ', coeff, ih]
      ring

theorem clade_weights_sum (cs ds : List Block) (A : ℝ)
    (hZ : jointHistories cs ds (fun a b => 1 / rising A (a + b)) ≠ 0) :
    let Z := jointHistories cs ds (fun a b => 1 / rising A (a + b))
    ∑ a ∈ Finset.range (compiled cs).length,
      ∑ b ∈ Finset.range (compiled ds).length, cladeWeight cs ds A Z a b = 1 := by
  dsimp
  let Z := jointHistories cs ds (fun a b => 1 / rising A (a + b))
  have hz : Z ≠ 0 := hZ
  have heq : (∑ a ∈ Finset.range (compiled cs).length,
      ∑ b ∈ Finset.range (compiled ds).length, cladeWeight cs ds A Z a b) =
      weight (compiled cs) (fun a => weight (compiled ds)
        (fun b => 1 / rising A (a + b))) / Z := by
    simp only [weight_eq_sum, cladeWeight]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [heq, ← joint_compression]
  exact div_self hz

end CorrelatedConcordance
