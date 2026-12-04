import SplitCollapse.FiniteProbability

namespace SplitCollapse
open scoped BigOperators
noncomputable section

theorem jc_nonnegative (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a x : DNA) :
    0 ≤ jc θ a x := by
  unfold jc
  split_ifs <;> linarith

theorem jc_normalized (θ : ℝ) (a : DNA) : ∑ x : DNA, jc θ a x = 1 := by
  fin_cases a <;> norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem jc_composition (α β : ℝ) (a b : DNA) :
    ∑ x : DNA, jc α a x * jc β x b = jc (α * β) a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem jc_collision_formula (θ : ℝ) (a b : DNA) :
    (∑ x : DNA, jc θ a x * jc θ b x) =
      if a = b then collisionCap θ else (1 - θ ^ 2) / 4 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [jc, collisionCap, Fin.sum_univ_succ] <;> ring

theorem jc_collision_le (θ : ℝ) (a b : DNA) :
    (∑ x : DNA, jc θ a x * jc θ b x) ≤ collisionCap θ := by
  rw [jc_collision_formula]
  split_ifs
  · exact le_rfl
  · unfold collisionCap
    nlinarith [sq_nonneg θ]

theorem jc_leaf_pair_normalized (θ : ℝ) (a b : DNA) :
    (∑ x : DNA × DNA, jc θ a x.1 * jc θ b x.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, jc_normalized, mul_one]
  exact jc_normalized θ a

theorem jc_leaf_moment (θ z : ℝ) (a b : DNA) :
    (∑ x : DNA × DNA,
      (jc θ a x.1 * jc θ b x.2) * (if x.1 = x.2 then z else 1)) =
      1 + (z - 1) * (∑ x : DNA, jc θ a x * jc θ b x) := by
  rw [Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;>
    norm_num [jc, Fin.sum_univ_succ] <;> ring

theorem jc_leaf_moment_bound (θ z : ℝ) (hz : 1 ≤ z) (a b : DNA) :
    (∑ x : DNA × DNA,
      (jc θ a x.1 * jc θ b x.2) * (if x.1 = x.2 then z else 1)) ≤
      1 + (z - 1) * collisionCap θ := by
  rw [jc_leaf_moment]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (jc_collision_le θ a b) (sub_nonneg.mpr hz)) 1

theorem agreement_power_product {L : Type*} [Fintype L] [DecidableEq L]
    (x : L → DNA × DNA) (z : ℝ) :
    z ^ pairAgreement x = ∏ l, if (x l).1 = (x l).2 then z else 1 := by
  rw [← Finset.prod_filter]
  simp [pairAgreement]

theorem jc_pair_normalized {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (h : L → DNA × DNA) : ∑ x, jcPair θ h x = 1 := by
  unfold jcPair
  rw [← Fintype.prod_sum (κ := fun _ : L => DNA × DNA)
    (fun l a => jc (θ l) (h l).1 a.1 * jc (θ l) (h l).2 a.2)]
  simp [jc_leaf_pair_normalized]

theorem jc_pair_nonnegative {L : Type*} [Fintype L]
    (θ : L → ℝ) (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (h x : L → DNA × DNA) : 0 ≤ jcPair θ h x := by
  unfold jcPair
  exact Finset.prod_nonneg (fun l _ => mul_nonneg
    (jc_nonnegative _ (h0 l) (h1 l) _ _) (jc_nonnegative _ (h0 l) (h1 l) _ _))

theorem pair_mixture_probability {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (q : (L → DNA × DNA) → ℝ) (hq : ∀ h, 0 ≤ q h) (hqsum : ∑ h, q h = 1) :
    (∀ x, 0 ≤ pairMixture θ q x) ∧ (∑ x, pairMixture θ q x = 1) := by
  constructor
  · intro x
    exact Finset.sum_nonneg (fun h _ =>
      mul_nonneg (hq h) (jc_pair_nonnegative θ h0 h1 h x))
  · unfold pairMixture
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, jc_pair_normalized, mul_one]
    exact hqsum

theorem conditional_pair_moment {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (h : L → DNA × DNA) (z : ℝ) :
    expectation (jcPair θ h) (fun x => z ^ pairAgreement x) =
      ∏ l, (∑ a : DNA × DNA,
        (jc (θ l) (h l).1 a.1 * jc (θ l) (h l).2 a.2) *
          (if a.1 = a.2 then z else 1)) := by
  unfold expectation
  simp_rw [jcPair, agreement_power_product, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : L => DNA × DNA) (fun l a =>
    (jc (θ l) (h l).1 a.1 * jc (θ l) (h l).2 a.2) *
      (if a.1 = a.2 then z else 1))).symm

theorem conditional_pair_moment_bound {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (h : L → DNA × DNA) (z : ℝ) (hz : 1 ≤ z) :
    expectation (jcPair θ h) (fun x => z ^ pairAgreement x) ≤ momentCap θ z := by
  rw [conditional_pair_moment]
  unfold momentCap
  apply Finset.prod_le_prod₀
  · intro l _
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg
    · exact mul_nonneg (jc_nonnegative _ (h0 l) (h1 l) _ _)
        (jc_nonnegative _ (h0 l) (h1 l) _ _)
    · split_ifs <;> linarith
  · intro l _
    exact jc_leaf_moment_bound _ z hz _ _

theorem mixed_pair_moment_bound {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (q : (L → DNA × DNA) → ℝ) (hq : ∀ h, 0 ≤ q h) (hqsum : ∑ h, q h = 1)
    (z : ℝ) (hz : 1 ≤ z) :
    expectation (pairMixture θ q) (fun x => z ^ pairAgreement x) ≤ momentCap θ z := by
  unfold expectation pairMixture
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ h, ∑ x, q h * jcPair θ h x * z ^ pairAgreement x) =
        ∑ h, q h * expectation (jcPair θ h) (fun x => z ^ pairAgreement x) := by
      simp [expectation, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ h, q h * momentCap θ z := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left
        (conditional_pair_moment_bound θ h0 h1 h z hz) (hq h)
    _ = momentCap θ z := by rw [← Finset.sum_mul, hqsum, one_mul]

theorem ancestral_pair_moment_bound {I L Ω : Type*} [Fintype L] [DecidableEq L]
    [Fintype Ω] (μ : Ω → ℝ) (X : Ω → I → L → DNA) (θ : L → ℝ)
    (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1) (i j : I)
    (hpair : HasAncestralPairLaw μ X θ i j) (z : ℝ) (hz : 1 ≤ z) :
    expectation μ (fun ω => z ^ (agreement (X ω i) (X ω j)).card) ≤ momentCap θ z := by
  rcases hpair with ⟨q, hq, hqsum, hqeq⟩
  have hm : expectation μ (fun ω => z ^ pairAgreement (pairOutput X i j ω)) =
      expectation (finiteMarginal μ (pairOutput X i j)) (fun x => z ^ pairAgreement x) :=
    marginal_expectation μ (pairOutput X i j) (fun x => z ^ pairAgreement x)
  have hf : finiteMarginal μ (pairOutput X i j) = pairMixture θ q := funext hqeq
  rw [hf] at hm
  have hm' : expectation μ (fun ω => z ^ (agreement (X ω i) (X ω j)).card) =
      expectation (pairMixture θ q) (fun x => z ^ pairAgreement x) := by
    exact hm
  rw [hm']
  exact mixed_pair_moment_bound θ h0 h1 q hq hqsum z hz

/-- Literal marginalization of two ancestral-state vectors and their independently
mutated tips.  The mixing law may contain arbitrary dependence between ancestors.
In an actual tree it is obtained by summing over the non-pendant edges. -/
theorem ancestral_joint_marginal {L : Type*} [Fintype L] [DecidableEq L]
    (θ : L → ℝ) (q : (L → DNA × DNA) → ℝ) (x : L → DNA × DNA) :
    finiteMarginal
      (fun hx : (L → DNA × DNA) × (L → DNA × DNA) => q hx.1 * jcPair θ hx.1 hx.2)
      Prod.snd x = pairMixture θ q x := by
  classical
  unfold finiteMarginal pairMixture
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  simp

end
end SplitCollapse
