module

public import FixedTierMixing.LayerCost

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {N : V → Finset V} {P : Kernel V}
  {μ : V → ℝ} {b : ℝ} {d : ℕ}

lemma folded_energy {T : Type*} [Fintype T] (g : MoveGraph N d) (p : Reversible P μ)
    (J : T → V) (M : ℕ) (fib : ∀ v, (univ.filter fun x => J x = v).card ≤ M) (f : V → ℝ) :
    (∑ x, nearEnergy N P μ f (J x)) ≤ 3 * (M : ℝ) * ballBound d 1 * energy P μ f := by
  refine (bound_fibers J M fib (nearEnergy N P μ f) ?_).trans ?_
  · intro x
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => local_nonneg p f _)
  have h := image_energy g p id Function.injective_id f
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans ?_
  apply le_of_eq
  ring

/-- `lem:display` -/
theorem display_variance {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J) (f : V → ℝ) :
    ∃ c : ℝ, (∑ v ∈ univ.image J, b * (f v - c)^2) ≤
      6 * m * M * ballBound d 1 * energy P μ f := by
  obtain ⟨c,hc⟩ := product_variance b hb.le (f ∘ J) (nearEnergy N P μ f ∘ J)
    (fun u v h => three_edge g p hb low f (emb.2 _ _ h))
  refine ⟨c,(sum_image_le_of_nonneg (fun _ _ => mul_nonneg hb.le (sq_nonneg _))).trans ?_⟩
  rw [← mul_sum]
  simp only [Function.comp_apply] at hc
  refine hc.trans ?_
  refine (mul_le_mul_of_nonneg_left (folded_energy g p J M emb.1 f)
    (show 0 ≤ 2 * (m : ℝ) by positivity)).trans ?_
  apply le_of_eq
  ring

/-- `thm:layer` -/
theorem layer_comparison {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d R L : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (b H : ℝ)
    (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J)
    (layers : Layers N R L univ (univ.image J)) :
    Comparison P μ (layerFactor d R L m M H b) := by
  intro f
  obtain ⟨c,hc⟩ := display_variance N d g P μ p b hb low J M emb f
  have h := layers_cost N P μ p b hb low f c _ _ R L layers
  let F := (4 + 2 * (R : ℝ))^L
  have hF : 0 ≤ F := by unfold F; positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hF)
  rw [← mul_sum] at h'
  refine ⟨c,?_⟩
  unfold second layerFactor
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  have ha : (∑ x, μ x * (f x - c)^2) ≤ H * ∑ x, (f x - c)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (high x) (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right ha hb.le,mul_le_mul_of_nonneg_left h' hh,
    mul_nonneg hh (energy_nonneg p f)]

end FixedTierMixing.Proof
