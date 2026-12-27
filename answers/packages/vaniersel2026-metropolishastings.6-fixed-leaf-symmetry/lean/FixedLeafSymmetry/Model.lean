module

public import FixedLeafSymmetry.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable (G : Net n)

def height := G.acyclic.choose
theorem climbs {x y : G.V} : 0 < G.w x y → G.height x < G.height y :=
  G.acyclic.choose_spec x y

theorem w_le_row (x y : G.V) : G.w x y ≤ (G.K x).out := by
  rw [← G.row x]
  exact single_le_sum (f := G.w x) (fun _ _ => Nat.zero_le _) (mem_univ y)

theorem w_le_col (x y : G.V) : G.w x y ≤ (G.K y).inn := by
  rw [← G.col y]
  exact single_le_sum (f := fun x => G.w x y) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem w_le (x y : G.V) : G.w x y ≤ 2 := by
  apply (G.w_le_row x y).trans
  cases G.K x <;> simp [Kind.out]

theorem root_count : #{x | G.K x = .root} = 1 := by
  obtain ⟨a, ha, hu⟩ := G.stem
  exact card_eq_one.mpr ⟨a, by ext; simp; exact ⟨fun h => hu _ h, by rintro rfl; exact ha⟩⟩

theorem leaf_count (i : Fin n) : #{x | G.K x = .leaf i} = 1 := by
  obtain ⟨a, ha, hu⟩ := G.leaves i
  exact card_eq_one.mpr ⟨a, by ext; simp; exact ⟨fun h => hu _ h, by rintro rfl; exact ha⟩⟩

theorem sizes : Fintype.card G.V = 2 * (n + G.rank) ∧ G.arcs = arcCount n G.rank := by
  have h₁ : G.arcs + 1 = Fintype.card G.V + G.rank := by
    have h (x : G.V) : (G.K x).inn + (if G.K x = .root then 1 else 0) =
        1 + (if G.K x = .ret then 1 else 0) := by cases G.K x <;> simp [Kind.inn]
    have hh := sum_congr (s₁ := univ) rfl (fun x _ => h x)
    simp only [sum_add_distrib, ← G.col, sum_boole, G.root_count, sum_const, card_univ,
      smul_eq_mul, mul_one] at hh
    unfold arcs rank
    rw [sum_comm]
    exact hh
  have h₂ : 2 * G.arcs + 2 * (1 + n) = 3 * Fintype.card G.V := by
    have h (x : G.V) : (G.K x).inn + (G.K x).out +
        2 * ((if G.K x = .root then 1 else 0) + ∑ i : Fin n, if G.K x = .leaf i then 1 else 0) =
        3 := by cases G.K x <;> simp [Kind.inn, Kind.out]
    have hl : (∑ x, ∑ i : Fin n, if G.K x = .leaf i then (1 : ℕ) else 0) = n := by
      rw [sum_comm]
      simp [G.leaf_count]
    have hh := sum_congr (s₁ := univ) rfl (fun x _ => h x)
    simp only [sum_add_distrib, ← G.col, ← G.row, ← mul_sum, hl, sum_const, card_univ,
      smul_eq_mul] at hh
    simp only [sum_boole, G.root_count] at hh
    rw [sum_comm (f := fun x y => G.w y x)] at hh
    unfold arcs
    omega
  unfold arcCount
  omega

variable {G} {H : Net n}

instance : Finite (G.Iso H) := Finite.of_injective Iso.f (fun _ _ h => Iso.ext h)

instance (G : Net n) : Nonempty (G.Iso G) := ⟨.refl _⟩

theorem Iso.rank_eq (e : G.Iso H) : G.rank = H.rank := by
  have h := Fintype.sum_equiv e.f (fun x => if G.K x = .ret then 1 else 0)
    (fun y => if H.K y = .ret then (1 : ℕ) else 0) (by simp [e.kind])
  simpa [rank] using h

theorem Iso.simple_iff (e : G.Iso H) : G.Simple ↔ H.Simple :=
  ⟨fun h x y => (e.symm.arc x y) ▸ h _ _, fun h x y => (e.arc x y) ▸ h _ _⟩

theorem order_pos (G : Net n) : 0 < G.order := Nat.card_pos

theorem order_rigid (h : ¬G.Symmetric) : G.order = 1 := by
  have he (e : G.Iso G) : e = Iso.refl G := by
    apply Iso.ext
    exact Equiv.ext fun x => by_contra fun hx => h ⟨e, x, hx⟩
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun e d => (he e).trans (he d).symm⟩, inferInstance⟩

end Net

end
end FixedLeafSymmetry
