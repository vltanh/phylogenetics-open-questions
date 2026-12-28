module

public import FixedTierMixing.Tensor
public import FixedTierMixing.Comparison

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {d : ℕ} {P : Kernel V} {μ : V → ℝ} {b : ℝ}

lemma three_support (g : MoveGraph N d) {x y : V} (w : Reach N univ 3 x y) :
    Reach N (ball N 1 x ∪ ball N 1 y) 3 x y := by
  cases w with
  | same => exact .same
  | @cons _ _ u _ _ h1 rest =>
    refine .cons (mem_union_left _ (in_ball (.same : Reach N univ 1 x x))) h1 ?_
    cases rest with
    | same => exact .same
    | @cons _ _ v _ _ h2 last =>
      have first : Reach N univ 1 x u := .cons (mem_univ _) h1 .same
      refine .cons (mem_union_left _ (in_ball first)) h2 ?_
      cases last with
      | same => exact .same
      | cons _ h3 done =>
        cases done
        have final : Reach N univ 1 y v := .cons (mem_univ _) (g.symm _ _ h3) .same
        exact .cons (mem_union_right _ (in_ball final)) h3 .same

noncomputable def nearEnergy (N : V → Finset V) (P : Kernel V) (μ f : V → ℝ) (x : V) : ℝ :=
  3 * ∑ v ∈ ball N 1 x, localEnergy P μ f v

lemma three_edge (g : MoveGraph N d) (p : Reversible P μ)
    (hb : 0 < b) (low : EdgeFloor P μ N b)
    (f : V → ℝ) {x y : V} (w : Reach N univ 3 x y) :
    b * (f x - f y)^2 ≤ nearEnergy N P μ f x + nearEnergy N P μ f y := by
  rw [sub_sq_comm]
  refine (localized_path N P μ p b hb low f _ _ _ _ (three_support g w)).trans ?_
  unfold nearEnergy
  rw [← mul_add,← sum_union_inter]
  norm_num
  exact sum_nonneg fun _ _ => local_nonneg p f _

lemma image_energy {T : Type*} [Fintype T] (g : MoveGraph N d) (p : Reversible P μ)
    (J : T → V) (hi : Function.Injective J) (f : V → ℝ) :
    (∑ x, nearEnergy N P μ f (J x)) ≤ 3 * (ballBound d 1 : ℝ) * energy P μ f := by
  refine le_trans (inject_sum J hi _ ?_) ?_
  · intro x
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => local_nonneg p f _)
  unfold nearEnergy
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (overlap _ _ (degree_ball_bound N d 1 g.degree)
    (ball_symm g) _ (local_nonneg p f)) (by norm_num)

/-- `lem:portal` -/
theorem embedded_variance {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (emb : Embedding3 N J) (f : V → ℝ) :
    ∃ c : ℝ, b * (∑ u, (f (J u) - c)^2) ≤
      6 * m * ballBound d 1 * energy P μ f := by
  obtain ⟨c,hc⟩ := product_variance b hb.le (f ∘ J) (nearEnergy N P μ f ∘ J)
    (fun u v h => three_edge g p hb low f (emb.2 _ _ h))
  refine ⟨c,hc.trans ?_⟩
  simp only [Function.comp_apply]
  exact (mul_le_mul_of_nonneg_left (image_energy g p J emb.1 f) (by positivity :
    0 ≤ 2 * (m : ℝ))).trans (by apply le_of_eq; ring)

end FixedTierMixing.Proof
