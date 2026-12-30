module

public import FixedLeafSymmetry.Model

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Tier

@[simp] theorem rep_rank (x : Tier n r) : x.rep.rank = r :=
  (Quotient.out (s := sameNet n r) x).property

def ofNet (G : Net n) (h : G.rank = r) : Tier n r :=
  Quotient.mk (sameNet n r) ⟨G, h⟩

theorem rep_iso (G : Net n) (h : G.rank = r) : Nonempty (G.Iso (ofNet G h).rep) :=
  Quotient.exact (Quotient.out_eq (s := sameNet n r) (ofNet G h)).symm

theorem eq_of_iso {x y : Tier n r} (e : x.rep.Iso y.rep) : x = y := by
  have h : Quotient.mk (sameNet n r) (Quotient.out (s := sameNet n r) x) =
      Quotient.mk (sameNet n r) (Quotient.out (s := sameNet n r) y) :=
    Quotient.sound (s := sameNet n r) ⟨e⟩
  exact (Quotient.out_eq (s := sameNet n r) x).symm.trans
    (h.trans (Quotient.out_eq (s := sameNet n r) y))

def num (x : Tier n r) : x.rep.V ≃ Fin (2 * (n + r)) :=
  Fintype.equivFinOfCardEq (by simpa using x.rep.sizes.1)

instance : Finite (Tier n r) := by
  let code (x : Tier n r) : (Fin (2 * (n + r)) → Kind n) ×
      (Fin (2 * (n + r)) → Fin (2 * (n + r)) → Fin 3) :=
    (fun i => x.rep.K (x.num.symm i),
      fun i j => ⟨x.rep.w (x.num.symm i) (x.num.symm j),
        Nat.lt_succ_of_le (x.rep.w_le _ _)⟩)
  apply Finite.of_injective code
  intro x y h
  apply eq_of_iso
  refine ⟨x.num.trans y.num.symm, fun a => ?_, fun a b => ?_⟩
  · simpa [code] using (congrFun (congrArg Prod.fst h) (x.num a)).symm
  · simpa [code] using (congrArg Fin.val
      (congrFun (congrFun (congrArg Prod.snd h) (x.num a)) (x.num b))).symm

instance : Fintype (Tier n r) := Fintype.ofFinite _

end Tier

theorem total_eq (n r : ℕ) : total n r = Fintype.card (Tier n r) := Nat.card_eq_fintype_card

theorem moved_eq (n r : ℕ) : moved n r = #{x : Tier n r | x.rep.Symmetric} := by
  rw [moved, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem simple_eq (n r : ℕ) : simple n r = #{x : Tier n r | x.rep.Simple} := by
  rw [simple, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem symmetric_eq (n r : ℕ) :
    symmetric n r = #{x : Tier n r | x.rep.Simple ∧ x.rep.Symmetric} := by
  rw [symmetric, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rigid_eq (n r : ℕ) :
    rigid n r = #{x : Tier n r | x.rep.Simple ∧ ¬x.rep.Symmetric} := by
  rw [rigid, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem weight_eq (n r : ℕ) : weight n r = ∑ x : Tier n r, x.rep.mass :=
  finsum_eq_sum_of_fintype _

theorem symmetric_le (n r : ℕ) : symmetric n r ≤ moved n r := by
  rw [symmetric_eq, moved_eq]
  exact card_le_card (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩)

/-- `lem:model` -/
theorem Proof.network_model (G : Net n) (r : ℕ) :
    Fintype.card G.V = 2 * (n + G.rank) ∧ G.arcs = arcCount n G.rank ∧ Finite (Tier n r) :=
  ⟨G.sizes.1, G.sizes.2, inferInstance⟩
end
end FixedLeafSymmetry
