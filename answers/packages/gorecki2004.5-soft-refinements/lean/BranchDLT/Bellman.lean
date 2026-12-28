module
public import BranchDLT.Packing
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

variable [Fintype I]

theorem compose (rule : P → Prop) (fee : P → ℤ) (A : P → I → Set ℤ)
    (v : P → I → ℤ) (x : ℤ)
    (values : ∀ p, rule p → ∀ i, (A p i).Nonempty → best (A p i) (v p i)) :
    best (assemble rule fee A) x ↔
      best {y | ∃ p, rule p ∧ (∀ i, (A p i).Nonempty) ∧ fee p + ∑ i, v p i = y} x := by
  let reduced := {y | ∃ p, rule p ∧ (∀ i, (A p i).Nonempty) ∧ fee p + ∑ i, v p i = y}
  have sub : reduced ⊆ assemble rule fee A := by
    rintro y ⟨p,hp,h,rfl⟩
    exact ⟨p,hp,v p,fun i => (values p hp i (h i)).1,rfl⟩
  have down (y) (hy : y ∈ assemble rule fee A) : ∃ z ∈ reduced, z ≤ y := by
    obtain ⟨p,hp,f,hf,rfl⟩ := hy
    have ne (i) : (A p i).Nonempty := ⟨f i,hf i⟩
    exact ⟨_,⟨p,hp,ne,rfl⟩,add_le_add le_rfl
      (sum_le_sum (fun i _ => (values p hp i (ne i)).2 _ (hf i)))⟩
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨z,hz,e⟩ := down x hx
    have b := le_antisymm e (h _ (sub hz))
    exact ⟨b ▸ hz,fun y hy => h y (sub hy)⟩
  · rintro ⟨hx,h⟩
    refine ⟨sub hx, fun y hy => ?_⟩
    obtain ⟨z,hz,e⟩ := down y hy
    exact (h z hz).trans e

theorem envelope (s : P → Set ℤ) (v : P → ℤ)
    (hv : ∀ p, (s p).Nonempty → best (s p) (v p)) (x : ℤ) :
    best {z | ∃ p, z ∈ s p} x ↔ best {z | ∃ p, (s p).Nonempty ∧ v p = z} x := by
  constructor
  · rintro ⟨⟨p,hp⟩,h⟩
    have b := hv p ⟨x,hp⟩
    refine ⟨⟨p,⟨x,hp⟩,le_antisymm (b.2 _ hp) (h _ ⟨p,b.1⟩)⟩,?_⟩
    rintro y ⟨q,hq,rfl⟩
    exact h _ ⟨q,(hv q hq).1⟩
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    refine ⟨⟨p,(hv p hp).1⟩,?_⟩
    rintro y ⟨q,hq⟩
    exact (h (v q) ⟨q,⟨y,hq⟩,rfl⟩).trans ((hv q ⟨y,hq⟩).2 y hq)

theorem shared (s : I → P → ℤ) (q : I → P) (p : P)
    (minimizes : ∀ i a, s i (q i) ≤ s i a) :
    (∑ i, s i (q i)) ≤ ∑ i, s i p ∧
    ((∑ i, s i (q i)) = ∑ i, s i p ↔ ∀ i, s i (q i) = s i p) := by
  refine ⟨sum_le_sum fun i _ => minimizes i p, ?_, fun h => sum_congr rfl fun i _ => h i⟩
  intro e i
  by_contra ne
  exact (ne_of_lt (sum_lt_sum (s := univ) (fun j _ => minimizes j p)
    ⟨i,mem_univ _,lt_of_le_of_ne (minimizes i p) ne⟩)) e

end BranchDLT
