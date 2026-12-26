import ShrinkingEdge.ModelDefs
import ShrinkingEdge.Sampling

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem event_mass_bounds {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : IsLaw p) (e : α → Prop) :
    0 ≤ (∑ a, if e a then p a else 0) ∧
      (∑ a, if e a then p a else 0) ≤ 1 := by
  classical
  constructor
  · apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact hp.1 a
    · exact le_rfl
  · rw [← hp.2]
    apply Finset.sum_le_sum
    intro a _
    split_ifs
    · exact le_rfl
    · exact hp.1 a

theorem event_mass_lipschitz {α : Type*} [Fintype α] (p q : α → ℝ)
    (e : α → Prop) :
    |(∑ a, if e a then p a else 0) - (∑ a, if e a then q a else 0)| ≤ l1 p q := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |(if e a then p a else 0) - (if e a then q a else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1 p q := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs <;> simp [abs_nonneg]

theorem corr_abs_le_one (r : ℕ) (hr : 2 ≤ r) (p : Pattern r → ℝ)
    (hp : IsLaw p) (i j : Fin 4) : |corr r p i j| ≤ 1 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r - 1 := by linarith
  have hm := event_mass_bounds p hp (fun x => leaf x i = leaf x j)
  rw [abs_le, corr]
  constructor
  · apply (le_div_iff₀ hr0).2
    nlinarith
  · apply (div_le_iff₀ hr0).2
    nlinarith

theorem corr_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (i j : Fin 4) :
    |corr r p i j - corr r q i j| ≤ ((r : ℝ) / (r - 1)) * l1 p q := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r - 1 := by linarith
  have hc : 0 ≤ (r : ℝ) / (r - 1) := div_nonneg (by linarith) hr0.le
  have hm := event_mass_lipschitz p q (fun x => leaf x i = leaf x j)
  have heq : corr r p i j - corr r q i j = ((r : ℝ) / (r - 1)) *
      ((∑ x, if leaf x i = leaf x j then p x else 0) -
       (∑ x, if leaf x i = leaf x j then q x else 0)) := by
    unfold corr
    ring
  rw [heq, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hm hc

theorem product_lipschitz (a b c d ε : ℝ)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) :
    |a * b - c * d| ≤ 2 * ε := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ |a - c| * 1 + 1 * |b - d| := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ ≤ 2 * ε := by linarith

theorem gap2_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap2 r p - gap2 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  have h1 := product_lipschitz _ _ _ _ (((r : ℝ) / (r - 1)) * l1 p q)
    (corr_abs_le_one r hr p hp 2 3) (corr_abs_le_one r hr q hq 0 1)
    (corr_lipschitz r hr p q 0 1) (corr_lipschitz r hr p q 2 3)
  have h2 := product_lipschitz _ _ _ _ (((r : ℝ) / (r - 1)) * l1 p q)
    (corr_abs_le_one r hr p hp 1 2) (corr_abs_le_one r hr q hq 0 3)
    (corr_lipschitz r hr p q 0 3) (corr_lipschitz r hr p q 1 2)
  calc
    _ = |(corr r p 0 1 * corr r p 2 3 - corr r q 0 1 * corr r q 2 3) -
        (corr r p 0 3 * corr r p 1 2 - corr r q 0 3 * corr r q 1 2)| := by
      unfold gap2
      congr 1
      ring
    _ ≤ |corr r p 0 1 * corr r p 2 3 - corr r q 0 1 * corr r q 2 3| +
        |corr r p 0 3 * corr r p 1 2 - corr r q 0 3 * corr r q 1 2| := abs_sub _ _
    _ ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by linarith

theorem gap3_lipschitz (r : ℕ) (hr : 2 ≤ r) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |gap3 r p - gap3 r q| ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by
  have h1 := product_lipschitz _ _ _ _ (((r : ℝ) / (r - 1)) * l1 p q)
    (corr_abs_le_one r hr p hp 2 3) (corr_abs_le_one r hr q hq 0 1)
    (corr_lipschitz r hr p q 0 1) (corr_lipschitz r hr p q 2 3)
  have h2 := product_lipschitz _ _ _ _ (((r : ℝ) / (r - 1)) * l1 p q)
    (corr_abs_le_one r hr p hp 1 3) (corr_abs_le_one r hr q hq 0 2)
    (corr_lipschitz r hr p q 0 2) (corr_lipschitz r hr p q 1 3)
  calc
    _ = |(corr r p 0 1 * corr r p 2 3 - corr r q 0 1 * corr r q 2 3) -
        (corr r p 0 2 * corr r p 1 3 - corr r q 0 2 * corr r q 1 3)| := by
      unfold gap3
      congr 1
      ring
    _ ≤ |corr r p 0 1 * corr r p 2 3 - corr r q 0 1 * corr r q 2 3| +
        |corr r p 0 2 * corr r p 1 3 - corr r q 0 2 * corr r q 1 3| := abs_sub _ _
    _ ≤ (4 * (r : ℝ) / (r - 1)) * l1 p q := by linarith

end
end ShrinkingEdge
