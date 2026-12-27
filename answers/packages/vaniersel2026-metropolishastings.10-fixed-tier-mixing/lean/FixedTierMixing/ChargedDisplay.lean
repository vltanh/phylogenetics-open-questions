module

public import FixedTierMixing.Charges

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:sparse` -/
theorem charged_display {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (k : ℕ) (emb : ChargedPaths N J k) (f : V → ℝ) :
    ∃ c : ℝ, (∑ v ∈ univ.image J, b * (f v - c)^2) ≤ 6 * k * energy P μ f := by
  obtain ⟨D,way,count⟩ := emb
  let e := fun i x => 3 * ∑ v ∈ D i x, localEnergy P μ f v
  have he (i : Fin m) (x y : Codes A) (h : ∀ j, j ≠ i → x j = y j) :
      b * ((f ∘ J) x - (f ∘ J) y)^2 ≤ e i x + e i y := by
    rw [sub_sq_comm]
    refine (localized_path N P μ p b hb low f _ _ _ _ (way i x y h)).trans ?_
    unfold e
    rw [← mul_add,← sum_union_inter]
    norm_num
    exact sum_nonneg fun _ _ => local_nonneg p f _
  obtain ⟨c,hc⟩ := coordinate_variance b hb.le (f ∘ J) e he
  refine ⟨c,(sum_image_le_of_nonneg (fun _ _ => mul_nonneg hb.le (sq_nonneg _))).trans ?_⟩
  rw [← mul_sum]
  simp only [Function.comp_apply] at hc
  refine hc.trans ?_
  have hsum : (∑ i, ∑ x, ∑ v ∈ D i x, localEnergy P μ f v) ≤
      (k : ℝ) * energy P μ f := by
    let F := fun a : Fin m × Codes A => D a.1 a.2
    have eq (a : Fin m × Codes A) :
        ∑ v ∈ F a, localEnergy P μ f v =
          ∑ v, if v ∈ F a then localEnergy P μ f v else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [← Fintype.sum_prod_type (f := fun a : Fin m × Codes A =>
      ∑ v ∈ F a, localEnergy P μ f v), sum_congr rfl (fun a _ => eq a), sum_comm]
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count v) (local_nonneg p f _)
  simp only [e, ← mul_sum]
  linarith

end FixedTierMixing.Proof
