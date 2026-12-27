module

public import FixedLeafSymmetry.Swap
public import FixedLeafSymmetry.Main

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

instance automorphisms : Group (G.Iso G) where
  one := Iso.refl G
  mul a b := b.trans a
  inv a := a.symm
  one_mul _ := Iso.ext (Equiv.ext fun _ => rfl)
  mul_one _ := Iso.ext (Equiv.ext fun _ => rfl)
  mul_assoc _ _ _ := Iso.ext (Equiv.ext fun _ => rfl)
  inv_mul_cancel a := Iso.ext (Equiv.ext fun x => a.f.symm_apply_apply x)

abbrev Sink (G : Net n) := {x // G.K x = .ret}
abbrev Parents (G : Net n) := ∀ x : G.Sink, {y // 0 < G.w y x.val}

def pull (e : G.Iso G) (x : G.Sink) : G.Sink :=
  ⟨e.f.symm x.val, (e.symm.kind _).trans x.property⟩

instance incomingOrders : MulAction (G.Iso G) G.Parents where
  smul e u x := ⟨e.f (u (pull e x)).val, by
    have h := e.arc (u (pull e x)).val (e.f.symm x.val)
    rw [e.f.apply_symm_apply] at h
    exact lt_of_lt_of_eq (u (pull e x)).property h.symm⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem parent_size (h : G.Simple) (x : G.Sink) :
    Fintype.card {y // 0 < G.w y x.val} = 2 := by
  have he : ∑ y, (if 0 < G.w y x.val then (1 : ℕ) else 0) = ∑ y, G.w y x.val :=
    sum_congr rfl fun y _ => by have := h y x.val; split <;> omega
  simpa [Fintype.card_subtype, G.col, x.property, Kind.inn] using he

theorem orders_card (h : G.Simple) : Fintype.card G.Parents = 2 ^ G.rank := by
  rw [Fintype.card_pi]
  simp_rw [parent_size h]
  simp [Sink, rank, Fintype.card_subtype]

theorem orders_free (e : G.Iso G) (u : G.Parents) (h : e • u = u) : e = 1 := by
  apply Iso.ext
  apply Equiv.ext
  intro x
  change e.f x = x
  by_contra hx
  obtain ⟨a,b,ha,hb,hab⟩ := e.exit ⟨x,hx⟩
  have he := e.arc a b
  rw [hb] at he
  obtain ⟨hs,hw⟩ := pair_shape (G.col_le b) hab
    (show 0 < G.w (e.f a) b by omega) ha.symm
  rw [G.col] at hs
  have hk : G.K b = .ret := by cases eq : G.K b <;> simp [eq, Kind.inn] at hs ⊢
  let t : G.Sink := ⟨b,hk⟩
  have ht : pull e t = t := Subtype.ext ((e.f.symm_apply_eq).mpr hb.symm)
  have hf := congrArg Subtype.val (congrFun h t)
  change e.f (u (pull e t)).val = (u t).val at hf
  rw [ht] at hf
  have hp : 0 < G.w (u t).val b := (u t).property
  rw [hw] at hp
  have h₁ : a ≠ (u t).val := fun h' => ha (by rw [h', hf])
  have h₂ : e.f a ≠ (u t).val := fun h' => h₁ (e.f.injective (h'.trans hf.symm))
  simp [point_ne h₁, point_ne h₂] at hp

end Net

/-- `lem:action` -/
theorem Proof.order_divides {G : Net n} (h : G.Simple) : G.order ∣ 2 ^ G.rank := by
  have : Fintype (G.Iso G) := Fintype.ofFinite _
  rw [Net.order, Nat.card_eq_fintype_card]
  exact parent_order_divisibility _ _ _ (Net.orders_card h) Net.orders_free

end
end FixedLeafSymmetry
