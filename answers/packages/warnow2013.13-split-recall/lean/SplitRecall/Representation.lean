module

public import SplitRecall.HiddenEdges

open scoped Classical

@[expose] public section

namespace SplitRecall.Latent

open Finset



variable {h : ℕ} {A : Type*}


variable {r p : ℕ}
open Vertex

theorem observed_eq (bits : Fin r → Bool) (x : Vertex r p h → A) (y : Leaf r p h → A) :
    (∀ a, x (namedVertex bits a) = y a) ↔
      x ∘ tip = (observed A r p h y).1 ∧
      ∀ b, (x ∘ marker (swap bits b)) ∘ bottom = (observed A r p h y).2 b := by
  constructor
  · intro l
    exact ⟨funext fun i => l (.inl i),fun b => funext fun i => l (.inr (b,i))⟩
  rintro ⟨a,b⟩ (i|⟨j,i⟩)
  · exact congrFun a i
  exact congrFun (b j) i

noncomputable def weighted (pi : A → ℝ) (P : A → A → ℝ)
    (bits : Fin r → Bool) (y : Leaf r p h → A)
    (w : (Fin (p+2*r+2) → A) × (Fin (p+4) → A) × (Slot r → Address h → A)) :=
  if w.2.1 = (observed A r p h y).1 then
    spineLaw pi P (p+2*r+1) w.1 *
      ((∏ j : Fin (p+4), P (w.1 (anchor r j)) (w.2.1 j)) *
      ∏ b, hiddenBlock P (w.1 (slot p bits b)) ((observed A r p h y).2 b) (w.2.2 b))
  else 0

theorem marked (P : A → A → ℝ) (z : Slot r → A) (y : Slot r → Block A h)
    (x : Slot r → Address h → A) :
    (∏ b, hiddenBlock P (z b) (y b) (x b)) =
      if ∀ b, x b ∘ bottom = y b then ∏ b, blockWeight P (z b) (x b) else 0 := by
  unfold hiddenBlock
  exact Fintype.prod_ite_zero (p := fun b => x b ∘ bottom = y b)
    (f := fun b => blockWeight P (z b) (x b))

theorem weight_eq (pi : A → ℝ) (P : A → A → ℝ)
    (bits : Fin r → Bool) (y : Leaf r p h → A) (x : Vertex r p h → A) :
    (if ∀ a, x (namedVertex bits a) = y a then
      pi (x root) * ∏ e ∈ edges r p h, P (x e.1) (x e.2) else 0)
      = weighted pi P bits y (latent bits A p h x) := by
  unfold weighted
  rw [marked P (fun b => (latent bits A p h x).1 (slot p bits b))
    (observed A r p h y).2 (latent bits A p h x).2.2]
  simp only [latent,Equiv.coe_fn_mk,observed_eq,edge_weight pi P bits x]
  split_ifs <;> simp_all

end SplitRecall.Latent

namespace SplitRecallResult

open SplitRecall SplitRecall.Latent Finset

theorem leafLaw_eq_graph {A : Type*} [Fintype A] {r p h : ℕ}
    (pi : A → ℝ) (P : A → A → ℝ) (bits : Fin r → Bool) (y : Leaf r p h → A) :
    leafLaw pi P bits y =
      ∑ x : Vertex r p h → A,
        if ∀ a, x (namedVertex bits a) = y a then
          pi (x root) * ∏ e ∈ edges r p h, P (x e.1) (x e.2) else 0 := by
  symm
  refine (Fintype.sum_equiv (latent bits A p h) _ (weighted pi P bits y)
    (weight_eq pi P bits y)).trans ?_
  rw [Fintype.sum_prod_type]
  rw [leafLaw,mix]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  let z := (observed A r p h y).1
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp only [weighted,z,ite_true,← mul_sum,pairLaw,productLaw]
    congr 2
    simp_rw [block_sum]
    exact (Fintype.prod_sum (fun b => hiddenBlock P (c (slot p bits b))
      ((observed A r p h y).2 b))).symm
  intro a _ g
  simp [weighted,show a ≠ (observed A r p h y).1 from g]

end SplitRecallResult
