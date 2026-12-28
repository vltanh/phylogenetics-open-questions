module

public import ConfidenceNetworks.Sites
public import ConfidenceNetworks.Circular

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {A : Type*} [Fintype A] {t : ℕ}

theorem signed_mean (π Y : A → ℝ) (hp : ∑ a, π a = 1)
    (hY : ∀ a, -1 ≤ Y a ∧ Y a ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (he : ∑ a, π a * Y a = θ) :
    SiteModel π (fun a z => meanScore ((Y a + 1)/2) ((z + 1)/2)) θ := by
  have h := bounded_mean π (fun a => (Y a + 1) / 2) hp
    (fun a => by constructor <;> linarith [(hY a).1, (hY a).2]) ((θ + 1)/2)
    (by constructor <;> linarith [hθ.1, hθ.2]) (by
      simp only [← mul_div_assoc, mul_add, mul_one, ← sum_div, sum_add_distrib, hp, he])
  exact ⟨hθ.1, fun a x y hxy => h.2.1 a (by linarith),
    fun a z => h.2.2.1 a ((z + 1)/2), h.2.2.2⟩

theorem pair_product (π f g : A → ℝ) :
    ∑ x : A × A, (π x.1 * π x.2) * (f x.1 * g x.2) =
      (∑ a, π a * f a) * (∑ b, π b * g b) := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem circular_site (π : A → ℝ) (hp : ∑ a, π a = 1)
    (Y : Fin t → Fin t → A → ℝ) (D : Fin t → Fin t → ℝ) (c : ℝ) (hc : 0 < c)
    (hY : ∀ i j x, 0 ≤ Y i j x ∧ Y i j x ≤ 1)
    (he : ∀ i j, (∑ a, π a * Y i j a) = Real.exp (-D i j / c))
    (i j : Fin t) (hθ : 0 ≤ circularCoefficient D i j) :
    SiteModel (fun x : A × A => π x.1 * π x.2)
      (fun x => logRatioScore (Y i j x.1 * Y (previous i) (previous j) x.2)
        (Y i (previous j) x.1 * Y (previous i) j x.2) (c/2))
      (circularCoefficient D i j) := by
  have h (i j k l : Fin t) (x : A × A) :
      0 ≤ Y i j x.1 * Y k l x.2 ∧ Y i j x.1 * Y k l x.2 ≤ 1 :=
    ⟨mul_nonneg (hY _ _ _).1 (hY _ _ _).1,
      (mul_le_of_le_one_left (hY _ _ _).1 (hY _ _ _).2).trans (hY _ _ _).2⟩
  refine log_ratio (fun x : A × A => π x.1 * π x.2) (fun x => Y i j x.1 * Y (previous i) (previous j) x.2)
    (fun x => Y i (previous j) x.1 * Y (previous i) j x.2)
    (by simp [Fintype.sum_prod_type, ← mul_sum, hp]) (h _ _ _ _) (h _ _ _ _) _ (c/2) hθ
    (by positivity) ?_
  rw [pair_product, pair_product, he, he, he, he, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  unfold circularCoefficient
  congr 1
  field_simp
  ring

end ConfidenceNetworks
