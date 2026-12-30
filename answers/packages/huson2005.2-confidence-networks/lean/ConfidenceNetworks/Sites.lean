module

public import ConfidenceNetworks.Lottery

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {A : Type*} [Fintype A]

theorem fair_word {π : A → ℝ} {f : A → ℝ → ℝ} {θ : ℝ}
    (hp : ∑ a, π a = 1) (h : SiteModel π f θ) (b : Fin n → Bool) :
    ∑ x : Fin n → A, (∏ i, π (x i)) * wordMass (fun i => f (x i) θ) b = (1/2 : ℝ)^n := by
  have he (d : Bool) : ∑ a, π a * bitMass (f a θ) d = 1/2 := by
    cases d
    · simp only [bitMass, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, sum_sub_distrib,
        hp, h.2.2.2]
      norm_num
    · exact h.2.2.2
  simp only [wordMass, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => π x * bitMass (f x θ) (b i))]
  simp [he]

theorem site_marginal (π : A → ℝ) (_hn : ∀ a, 0 ≤ π a) (hp : ∑ a, π a = 1)
    (f : A → ℝ → ℝ) (θ L H : ℝ) (h : SiteModel π f θ)
    (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H) (n : ℕ) :
    siteProbability π f θ L H n = H - L := by
  simp only [siteProbability, site_randomization f _ θ _ _ h.1 (fun a => h.2.2.1 a θ),
    conditionalSite, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, fair_word hp h, fair_coverage n hl hh hle]

theorem site_network (π : A → ℝ) (hn : ∀ a, 0 ≤ π a) (hp : ∑ a, π a = 1)
    (f : Fin p → A → ℝ → ℝ) (θ : Fin p → ℝ) (L H α : ℝ) (m : Fin p → ℕ)
    (h : ∀ j, SiteModel π (f j) (θ j)) (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H)
    (level : (H-L)^p = 1 - α) :
    allSiteProbability π f θ L H m = 1 - α ∧
      ∀ j, siteProbability π (f j) (θ j) L H (m j) = H - L := by
  have hm (j) := site_marginal π hn hp (f j) (θ j) L H (h j) hl hh hle (m j)
  refine ⟨?_, hm⟩
  have he : allSiteProbability π f θ L H m = ∏ j, siteProbability π (f j) (θ j) L H (m j) :=
    (Fintype.prod_sum (fun (j : Fin p) (x : Fin (m j) → A) =>
      (∏ i, π (x i)) * acceptsSite (f j) x (θ j) L H)).symm
  simp [he, hm, level]

theorem bounded_mean (π Y : A → ℝ) (hp : ∑ a, π a = 1)
    (hY : ∀ a, 0 ≤ Y a ∧ Y a ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (he : ∑ a, π a * Y a = θ) : SiteModel π (fun a => meanScore (Y a)) θ := by
  refine ⟨hθ.1, ?_, ?_, ?_⟩
  · intro x a b hab
    simp only [meanScore]
    gcongr
  · intro x z
    have hz : max 0 (min z 1) ≤ (1:ℝ) := max_le (by norm_num) (min_le_right _ _)
    unfold meanScore
    constructor <;> linarith [(hY x).1, (hY x).2, le_max_left (0:ℝ) (min z 1)]
  · simp only [meanScore, min_eq_left hθ.2, max_eq_right hθ.1, ← mul_div_assoc,
      mul_sub, ← sum_div, sum_sub_distrib, ← sum_mul, he, hp]
    ring

theorem log_ratio (π a b : A → ℝ) (hp : ∑ x, π x = 1)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (θ c : ℝ) (hθ : 0 ≤ θ) (hc : 0 < c)
    (he : ∑ x, π x * a x = Real.exp (-θ / c) * ∑ x, π x * b x) :
    SiteModel π (fun x => logRatioScore (a x) (b x) c) θ := by
  refine ⟨hθ, ?_, ?_, ?_⟩
  · intro x y z hy
    simp only [logRatioScore]
    have hbx := (hb x).1
    gcongr
  · intro x z
    have hx : Real.exp (-(max 0 z) / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _)) hc.le)
    have hn := (Real.exp_pos (-(max 0 z) / c)).le
    unfold logRatioScore
    constructor <;> linarith [(ha x).1, (ha x).2,
      mul_nonneg hn (hb x).1, (mul_le_of_le_one_left (hb x).1 hx).trans (hb x).2]
  · simp only [logRatioScore, max_eq_right hθ, ← mul_div_assoc, ← sum_div, mul_sub,
      mul_add, mul_one, sum_sub_distrib, sum_add_distrib, hp, he]
    have e (x) : π x * (Real.exp (-θ/c) * b x) = Real.exp (-θ/c) * (π x * b x) := by ring
    simp only [e, ← mul_sum]
    ring

end ConfidenceNetworks
