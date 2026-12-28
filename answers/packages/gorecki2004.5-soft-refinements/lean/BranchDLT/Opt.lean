module
public import BranchDLT.Search
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

variable [Fintype I]

theorem hardOpt [Nonempty I] (stay : P) (A : I → P → Set ℤ)
    (v : I → P → ℤ) (a b : ℤ) (c : I → P → ℤ) (ha : 0 ≤ a)
    (values : ∀ i p, (A i p).Nonempty → best (A i p) (v i p)) (z : ℤ) :
    best (assemble (fun h : ℤ × (I → P) =>
        0 ≤ h.1 ∧ exactLCA stay h.2 ∧ capacity stay h.1 h.2 ∧
        (h.1 = 0 ∨ ∃ p, p ≠ stay ∧ load h.2 p = h.1))
      (fun h => total c a b h.1 h.2) (fun h i => A i (h.2 i))) z ↔
    best {y | ∃ m f, 0 ≤ m ∧ m < (Fintype.card I : ℤ) ∧
      works (fun i p => (A i p).Nonempty) stay m f ∧
      total (fun i p => c i p + v i p) a b m f = y} z := by
  have e (m : ℤ) (f : I → P) :
      total c a b m f + (∑ i, v i (f i)) = total (fun i p => c i p + v i p) a b m f := by
    simp [total, sum_add_distrib, add_assoc]
  rw [compose _ _ (fun (h : ℤ × (I → P)) i => A i (h.2 i)) (fun h i => v i (h.2 i)) _ (fun h _ i => values i (h.2 i))]
  let full := {y | ∃ m f, 0 ≤ m ∧ exactLCA stay f ∧ capacity stay m f ∧
      (m = 0 ∨ ∃ p, p ≠ stay ∧ load f p = m) ∧
      (∀ i, (A i (f i)).Nonempty) ∧ total (fun i p => c i p + v i p) a b m f = y}
  let box := {y | ∃ m f, 0 ≤ m ∧ m < (Fintype.card I : ℤ) ∧
      works (fun i p => (A i p).Nonempty) stay m f ∧
      total (fun i p => c i p + v i p) a b m f = y}
  have sub : full ⊆ box := by
    rintro y ⟨m,f,lo,lca,cap,h,ok,rfl⟩
    refine ⟨m,f,lo,?_,⟨ok,cap⟩,rfl⟩
    rcases h with rfl|⟨p,hp,u⟩
    · exact_mod_cast Fintype.card_pos
    · have r := (ancestry stay f).mp lca p hp
      omega
  have down (y) (hy : y ∈ box) : ∃ x ∈ full, x ≤ y := by
    obtain ⟨m,f,lo,hi,⟨ok,cap⟩,rfl⟩ := hy
    obtain ⟨l,p,q,d,h,bnd⟩ := tighten (fun i p => c i p + v i p) a b ha stay m lo f cap
    have hl : exactLCA stay f := (ancestry stay f).mpr fun t ht => by
      have g := cap t ht
      omega
    exact ⟨_,⟨l,f,p,hl,d,h,ok,rfl⟩,bnd⟩
  have pr : best full z ↔ best box z := by
    constructor
    · rintro ⟨u,h⟩
      refine ⟨sub u,fun y hy => ?_⟩
      obtain ⟨x,hx,bx⟩ := down y hy
      exact (h x hx).trans bx
    · rintro ⟨u,h⟩
      obtain ⟨x,hx,bx⟩ := down z u
      have eq := le_antisymm bx (h x (sub hx))
      exact ⟨eq ▸ hx,fun y hy => h y (sub hy)⟩
  rw [← show best full z ↔ best box z from pr]
  apply Iff.of_eq
  apply congrArg (fun x => best x z)
  ext y
  simp only [full,Set.mem_ofPred_eq, Prod.exists, e]
  simp only [and_assoc]

end BranchDLT
