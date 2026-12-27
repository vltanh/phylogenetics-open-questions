module
public import BranchDLT.Convex
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

variable [Fintype I]

theorem sizeLoad (f : I → P) (p : P) :
    load f p = (Fintype.card {i // f i = p} : ℤ) := by
  simp [load, unitAt, Fintype.card_subtype]

theorem pack (stay : P) (m : ℕ) (f : I → P) :
    packing stay m f ↔ capacity stay m f := by
  constructor
  · rintro ⟨row,h,b⟩ p hp
    let e (i : {i // f i = p}) : Fin m := ⟨row i, h i (by rw [i.property]; exact hp)⟩
    have inj : Function.Injective e := by
      intro i j he
      exact Subtype.ext (b i j (i.property.trans j.property.symm)
        (by rw [i.property]; exact hp) (congrArg Fin.val he))
    have a := Fintype.card_le_of_injective e inj
    rw [Fintype.card_fin] at a
    rw [sizeLoad]
    omega
  · intro h
    let row (p : P) (x : {i // f i = p}) := ((Fintype.equivFin _) x).val
    refine ⟨fun i => row (f i) ⟨i,rfl⟩, ?_, ?_⟩
    · intro i hi
      have z := h _ hi
      rw [sizeLoad] at z
      exact lt_of_lt_of_le ((Fintype.equivFin {j // f j = f i}) ⟨i,rfl⟩).isLt (by omega)
    · have eq (i j : I) (p q : P) (a : f i = p) (b : f j = q) (e : p = q)
          (r : row p ⟨i,a⟩ = row q ⟨j,b⟩) : i = j := by
        cases e
        have z : (⟨i,a⟩ : {i // f i = p}) = ⟨j,b⟩ :=
          (Fintype.equivFin _).injective (Fin.ext r)
        exact congrArg Subtype.val z
      exact fun i j e _ r => eq i j (f i) (f j) rfl rfl e r

theorem ancestry [Nonempty I] (stay : P) (f : I → P) :
    exactLCA stay f ↔ capacity stay (Fintype.card I - 1 : ℤ) f := by
  have h (p : P) : load f p ≤ (Fintype.card I : ℤ) - 1 ↔ ∃ i, f i ≠ p := by
    constructor
    · intro a
      by_contra! b
      simp [load, unitAt, b] at a
    · rintro ⟨i,hi⟩
      have z : (univ.filter fun j => f j = p) ⊂ univ := by
        refine ssubset_iff_of_subset (subset_univ _) |>.mpr ?_
        exact ⟨i,mem_univ _,by simp [hi]⟩
      have a := card_lt_card z
      rw [card_univ] at a
      simp only [load, unitAt, sum_boole]
      omega
  unfold capacity exactLCA
  simp only [h]
  constructor
  · rintro (⟨i,hi⟩|⟨i,j,hij⟩) p hp
    · exact ⟨i,hi ▸ Ne.symm hp⟩
    · by_cases hi : f i = p
      · exact ⟨j,fun b => hij (hi.trans b.symm)⟩
      · exact ⟨i,hi⟩
  · intro u
    obtain ⟨i⟩ := ‹Nonempty I›
    by_cases hi : f i = stay
    · exact Or.inl ⟨i,hi⟩
    obtain ⟨j,hj⟩ := u (f i) hi
    exact Or.inr ⟨j,i,hj⟩

end BranchDLT
