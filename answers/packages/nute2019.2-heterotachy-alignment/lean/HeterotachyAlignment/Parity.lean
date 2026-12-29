module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment
open Finset

private lemma sum_signs (f g : Fin 3 → ℝ) (h : Bool → ℝ) (k : Fin 3 → ℝ)
    (law : ∀ i, (∑ b, (f i + g i * bitSign b) * h b) = 2 * k i) :
    (∑ z : Fin 3 → Bool, (∏ i, (f i + g i * bitSign (z i))) * ∏ i, h (z i)) =
      8 * ∏ i, k i := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 3 => Bool)
    (fun i b => (f i + g i * bitSign b) * h b)]
  simp only [law, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  norm_num

private lemma sum_parity (σ : ℝ) (f g : Leaf → ℝ) :
    (∑ z : Fin 3 → Bool, ∏ i, (f i + g i * pendantSign σ z i)) =
      8 * ((∏ i, f i) + σ * ∏ i, g i) := by
  let u (i : Fin 3) := f i.castSucc
  let v (i : Fin 3) := g i.castSucc
  let A (z : Fin 3 → Bool) := ∏ i, (u i + v i * bitSign (z i))
  have plain : (∑ z, A z) = 8 * ∏ i, u i := by
    have e := sum_signs u v (fun _ => 1) u (by intro i; simp [bitSign]; ring)
    simpa [A] using e
  have signed : (∑ z, A z * ∏ i, bitSign (z i)) = 8 * ∏ i, v i :=
    sum_signs u v bitSign v (by intro i; simp [bitSign]; ring)
  have step (z : Fin 3 → Bool) :
      (∏ i, (f i + g i * pendantSign σ z i)) =
        A z * f (Fin.last 3) + (A z * ∏ i, bitSign (z i)) * (g (Fin.last 3) * σ) := by
    rw [Fin.prod_univ_castSucc]
    have first (i : Fin 3) : pendantSign σ z i.castSucc = bitSign (z i) := by
      simp [pendantSign]
    have last : pendantSign σ z (Fin.last 3) = σ * ∏ i, bitSign (z i) := by
      simp [pendantSign]
    simp_rw [first, last]
    dsimp [A, u, v]
    ring
  simp_rw [step]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, plain, signed, Fin.prod_univ_castSucc f,
    Fin.prod_univ_castSucc g]
  dsimp [u, v]
  ring

private lemma sum_subset (σ : ℝ) (S : Finset Leaf) (f g : Leaf → ℝ) :
    (∑ z : Fin 3 → Bool, ∏ i ∈ S, (f i + g i * pendantSign σ z i)) =
      8 * ((∏ i ∈ S, f i) + σ * (if S = univ then ∏ i, g i else 0)) := by
  let F (i : Leaf) := if i ∈ S then f i else 1
  let G (i : Leaf) := if i ∈ S then g i else 0
  have mask (z : Fin 3 → Bool) :
      (∏ i, (F i + G i * pendantSign σ z i)) =
        ∏ i ∈ S, (f i + g i * pendantSign σ z i) := by
    rw [← Fintype.prod_ite_mem S (fun i => f i + g i * pendantSign σ z i)]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [F, G, hi]
  have zero : (∏ i, G i) = if S = univ then ∏ i, g i else 0 := by
    split
    · next e => simp [G, e]
    · next e =>
        obtain ⟨i, hi⟩ := not_forall.mp (mt eq_univ_of_forall e)
        exact prod_eq_zero (mem_univ i) (by simp [G, hi])
  simp_rw [← mask]
  rw [sum_parity, zero, show (∏ i, F i) = ∏ i ∈ S, f i from Fintype.prod_ite_mem S f]

private lemma mixed_sum {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (S : Finset Leaf) (x : Pattern α) :
    mixed M σ S x = baseline M S x + σ * (if S = univ then interaction M x else 0) := by
  have edge (a b : α) (z : Fin 3 → Bool) (i : Leaf) :
      kernel M.freq (M.pendant i + M.delta i * pendantSign σ z i) (parentState a b i) (x i) =
        kernel M.freq (M.pendant i) (parentState a b i) (x i) +
        (M.delta i * centered M.freq (parentState a b i) (x i)) * pendantSign σ z i := by
    unfold kernel
    ring
  unfold mixed baseline emission interaction
  simp_rw [edge]
  rw [sum_comm, sum_div]
  by_cases e : S = univ
  · rw [ite_eq_left e]
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum, sum_subset, ite_eq_left e, prod_mul_distrib]
    ring
  · rw [ite_eq_right e, mul_zero, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum, sum_subset, ite_eq_right e, mul_zero, add_zero]
    ring

theorem proper_marginals {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (hS : S ≠ Finset.univ)
    (x : Pattern α) :
    mixed M σ S x = baseline M S x := by
  rcases hs with rfl | rfl <;> rw [mixed_sum, ite_eq_right hS, mul_zero, add_zero]

theorem full_interaction {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : Pattern α) :
    mixed M σ Finset.univ x = baseline M Finset.univ x + σ * interaction M x := by
  rcases hs with rfl | rfl <;> rw [mixed_sum, ite_eq_left rfl]

end HeterotachyAlignment
