module
public import BranchDLT.Costs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

theorem upward {i : ℤ} {motive : ℤ → Prop} (j : ℤ) (h : i ≤ j)
    (base : motive i) (succ : ∀ x, i ≤ x → motive x → motive (x+1)) : motive j := by
  have p (k : ℕ) : motive (i+k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact succ _ (by omega) ih
  have z := p (j-i).toNat
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at z

theorem rise (C : ℤ → ℤ) (l r : ℤ)
    (cv : ∀ x, l < x → x < r → 2*C x ≤ C (x-1) + C (x+1))
    (i j : ℤ) (a : l ≤ i) (b : i ≤ j) (c : j < r) :
    C (i+1) - C i ≤ C (j+1) - C j := by
  refine upward (motive := fun x => x < r → C (i+1) - C i ≤ C (x+1) - C x)
    j b (fun _ => le_rfl) ?_ c
  · intro j h ih c
    have s := ih (by omega)
    have t := cv (j+1) (by omega) c
    rw [add_sub_cancel_right] at t
    omega

theorem cut (C : ℤ → ℤ) (l r : ℤ)
    (cv : ∀ x, l < x → x < r → 2*C x ≤ C (x-1) + C (x+1))
    (m : ℤ) (lo : l ≤ m) (hi : m < r) :
    (C m ≤ C (m+1) → ∀ x, m ≤ x → x ≤ r → C m ≤ C x) ∧
    (C (m+1) ≤ C m → ∀ x, l ≤ x → x ≤ m+1 → C (m+1) ≤ C x) := by
  constructor
  · intro step x h
    refine upward (motive := fun y => y ≤ r → C m ≤ C y) x h (fun _ => le_rfl) ?_
    · intro j hj ih e
      have u := ih (by omega)
      have v := rise C l r cv m j lo hj (by omega)
      omega
  · intro step x lx xm
    have h (y : ℤ) (xy : x ≤ y) (ym : y ≤ m+1) : C y ≤ C x := by
      refine upward (motive := fun z => z ≤ m+1 → C z ≤ C x) y xy (fun _ => le_rfl) ?_ ym
      · intro j hj ih ym
        have u := ih (by omega)
        have v := rise C l r cv j m (by omega) (by omega) hi
        omega
    exact h _ xm le_rfl

variable [Fintype I] [Fintype P]

theorem assignment (w : I → P → ℤ) (ok : I → P → Prop) (u : I → ℤ) (v : P → ℤ)
    (signs : ∀ p, v p ≤ 0) (dual : ∀ i p, ok i p → u i + v p ≤ w i p)
    (f : I → P) (fi : Function.Injective f) (allowed : ∀ i, ok i (f i))
    (tight : ∀ i, u i + v (f i) = w i (f i))
    (free : ∀ p, (∀ i, f i ≠ p) → v p = 0) :
    (∀ i, ok i (f i)) ∧ ∀ g : I → P, Function.Injective g → (∀ i, ok i (g i)) →
        (∑ i, w i (f i)) ≤ ∑ i, w i (g i) := by
  refine ⟨allowed,?_⟩
  intro g gi hg
  have b (a : I → P) (inj : Function.Injective a) :
      (∑ i, v (a i)) = ∑ p ∈ univ.image a, v p := (sum_image inj.injOn).symm
  have full : (∑ i, v (f i)) = ∑ p, v p := by
    rw [b f fi]
    refine sum_subset (subset_univ _) fun p _ h => free p ?_
    exact fun i e => h (mem_image.mpr ⟨i,mem_univ _,e⟩)
  have small : (∑ p, v p) ≤ ∑ i, v (g i) := by
    rw [b g gi, ← sum_sdiff (subset_univ (univ.image g))]
    exact add_le_of_nonpos_left (sum_nonpos fun p _ => signs p)
  have hh := sum_le_sum (s := univ) fun i _ => dual i _ (hg i)
  rw [sum_add_distrib] at hh
  simp only [← tight, sum_add_distrib, full]
  exact (add_le_add le_rfl small).trans hh

end BranchDLT
