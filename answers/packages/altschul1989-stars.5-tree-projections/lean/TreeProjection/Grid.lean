module
public import TreeProjection.Tables
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {N A : Type}


structure Model (N E A : Type) where
  len : N → ℕ
  symbol : N → ℕ → A
  charge : (N → Option A) → E → ℝ
  nn : ∀ l e, 0 ≤ charge l e

def keep (S : Finset N) (x : N → ℕ) (i : N) := if i ∈ S then x i else 0

def advances (M : Model N E A) (x y : N → ℕ) (l : N → Option A) (i : N) :=
  (x i = y i ∧ l i = none) ∨
  (y i = x i + 1 ∧ y i ≤ M.len i ∧ l i = some (M.symbol i (x i)))

def grid (M : Model N E A) (S : Finset N) (F : Finset E) : Problem (N → ℕ) E where
  src := 0
  dst := keep S M.len
  edges := F
  arc x y a := x ≠ y ∧ keep S x = x ∧ keep S y = y ∧
    ∃ l, (∀ i ∈ S, advances M x y l i) ∧ a = M.charge l
  nn := by
    rintro x y a ⟨_,_,_,l,_,rfl⟩ e
    exact M.nn l e

def agrees (S : I → Finset E) (adj : E → E → Prop) (code : E → I → ℝ) :=
  ∀ i e f, e ∈ S i → f ∈ S i → adj e f → code e i = code f i

def connected (S : I → Finset E) (adj : E → E → Prop) :=
  ∀ i e f, e ∈ S i → f ∈ S i →
    Relation.ReflTransGen (fun a b => a ∈ S i ∧ b ∈ S i ∧ adj a b) e f

def reachablePrice [Fintype I] (feas : I → ℝ → Prop) (base : ℝ) :=
  {v : ℝ | ∃ x : I → ℝ, (∀ i, feas i (x i)) ∧ v = base + ∑ i, x i}

end TreeProjection
