module
public import LinkedNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype I]

omit [Fintype X] in
theorem rate_paths (c : X → ℝ) (p q : X → I → ℝ) (η δ : ℝ) (he : 0 < η) (hd : 0 ≤ δ)
    (hc : ∀ x, 0 ≤ c x) (lo : ∀ x i, η ≤ p x i ∧ η ≤ q x i)
    (near : ∀ x i, |p x i - q x i| ≤ δ) :
    factorBound (fun x => rateWeight (c x) (p x)) (fun x => rateWeight (c x) (q x))
      ((1+δ/η)^Fintype.card I) := by
  intro x
  have bound (u v : I → ℝ) (hu : ∀ i, η ≤ u i) (hv : ∀ i, η ≤ v i)
      (diff : ∀ i, u i - v i ≤ δ) :
      rateWeight (c x) u ≤ (1+δ/η)^Fintype.card I * rateWeight (c x) v := by
    unfold rateWeight
    rw [mul_left_comm ((1+δ/η)^Fintype.card I)]
    apply mul_le_mul_of_nonneg_left _ (hc x)
    calc
      _ ≤ ∏ i, (1+δ/η) * v i := by
        apply prod_le_prod₀ (fun i _ => he.le.trans (hu i))
        intro i _
        have lim := mul_le_mul_of_nonneg_left (hv i) (div_nonneg hd he.le)
        rw [div_mul_cancel₀ _ he.ne'] at lim
        linarith only [lim,diff i]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]
  have hp (i : I) := (lo x i).1
  have hq (i : I) := (lo x i).2
  exact ⟨mul_nonneg (hc x) (prod_nonneg fun i _ => he.le.trans (hp i)),
    bound _ _ hp hq (fun i => (abs_le.mp (near x i)).2),
    bound _ _ hq hp (fun i => by linarith only [(abs_le.mp (near x i)).1])⟩

theorem factor_push (p q : X → ℝ) (s : X → Y) (B : ℝ) (h : factorBound p q B) :
    factorBound (push p s) (push q s) B := by
  intro y
  have bound (u v : X → ℝ) (le : ∀ x, u x ≤ B * v x) :
      push u s y ≤ B * push v s y := by
    unfold push
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    by_cases eq : s x = y
    · simpa [eq] using le x
    · simp [eq]
  exact ⟨sum_nonneg fun x _ => ite_nonneg (h x).1 le_rfl,
    bound p q (fun x => (h x).2.1), bound q p (fun x => (h x).2.2)⟩

omit [Fintype X] in
theorem factor_select (p q : X → ℝ) (D : X → Prop) (B : ℝ) (h : factorBound p q B) :
    factorBound (selected p D) (selected q D) B := by
  intro x
  by_cases hx : D x
  · simpa [selected,hx] using h x
  · simp [selected,hx]

end LinkedNeutrality
