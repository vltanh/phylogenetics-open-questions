import BoundedIndegree.Ports
import BoundedIndegree.Layers

namespace BoundedIndegree

universe u v

variable {A : Type u} {B : Type v} (R : A → B → Prop)

def portSigmaEquiv : IncidencePort R ≃ (Σ a : A, {b : B // R a b}) where
  toFun p := ⟨portSource p, portTarget p, p.property⟩
  invFun p := ⟨(p.1, p.2.1), p.2.property⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p with | mk a b => cases b; rfl

theorem port_card [Fintype A] [Fintype B] [DecidableRel R] :
    Fintype.card (IncidencePort R) = ∑ a : A, Fintype.card {b : B // R a b} := by
  rw [Fintype.card_congr (portSigmaEquiv R), Fintype.card_sigma]

theorem port_card_bound [Fintype A] [Fintype B] [DecidableRel R] (d : ℕ)
    (h : ∀ a, Fintype.card {b : B // R a b} ≤ d) :
    Fintype.card (IncidencePort R) ≤ Fintype.card A * d := by
  rw [port_card]
  calc
    (∑ a : A, Fintype.card {b : B // R a b}) ≤ ∑ _a : A, d :=
      Finset.sum_le_sum (fun a _ => h a)
    _ = Fintype.card A * d := by simp

/-- The actual next-layer fiber injects into the old vertex's incoming neighbours. -/
theorem layer_fiber_bound {V : Type u} [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (old : V → Prop) [DecidablePred old]
    (a : {v // old v}) (d : ℕ)
    (h : Fintype.card {v : V // E v a.1} ≤ d) :
    Fintype.card {b : {v // NewVertex E old v} // LayerIncidence E old a b} ≤ d := by
  classical
  let inject : {b : {v // NewVertex E old v} // LayerIncidence E old a b} →
      {v : V // E v a.1} := fun b => ⟨b.1.1, b.property⟩
  have hi : Function.Injective inject := by
    intro b c hbc
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : {v : V // E v a.1} => x.1) hbc
  exact (Fintype.card_le_of_injective inject hi).trans h

/-- Both old vertices and ports are retained in the permutation action. -/
theorem lifted_domain_bound (a p d n : ℕ) (ha : a ≤ n) (hp : p ≤ a * d) :
    a + p ≤ (d + 1) * n := by
  calc
    a + p ≤ a + a * d := Nat.add_le_add_left hp a
    _ = (d + 1) * a := by ring
    _ ≤ (d + 1) * n := Nat.mul_le_mul_left _ ha

variable {P : Type u} {C : Type v}

def fiberAction (q : P → C) (p : P ≃ P) (h : ∀ x, q (p x) = q x) (c : C) :
    {x : P // q x = c} ≃ {x : P // q x = c} where
  toFun x := ⟨p x.1, (h x.1).trans x.property⟩
  invFun y := ⟨p.symm y.1, by
    have hy := h (p.symm y.1)
    rw [p.apply_symm_apply] at hy
    exact hy.symm.trans y.property⟩
  left_inv x := by apply Subtype.ext; exact p.symm_apply_apply x.1
  right_inv y := by apply Subtype.ext; exact p.apply_symm_apply y.1

/-- The source-fixing kernel embeds faithfully into the product of its fiber actions. -/
theorem fiber_action_faithful (q : P → C) (p r : P ≃ P)
    (hp : ∀ x, q (p x) = q x) (hr : ∀ x, q (r x) = q x)
    (h : ∀ c, fiberAction q p hp c = fiberAction q r hr c) : p = r := by
  apply Equiv.ext
  intro x
  have hh := congrArg
    (fun e : {z : P // q z = q x} ≃ {z : P // q z = q x} =>
      (e ⟨x, rfl⟩).1) (h (q x))
  exact hh

end BoundedIndegree
