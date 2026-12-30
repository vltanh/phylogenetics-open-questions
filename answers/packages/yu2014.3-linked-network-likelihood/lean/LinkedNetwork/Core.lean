module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

abbrev Op (α : Type) := (α → ℝ) → α → ℝ

variable {α E : Type}

def unitPay (F : α → ℝ) := ∀ s, F s ∈ Set.Icc (0:ℝ) 1

structure Law (K : Op α) : Prop where
  mono : ∀ {F G : α → ℝ}, (∀ s, F s ≤ G s) → ∀ s, K F s ≤ K G s
  const : ∀ (a : ℝ) s, K (fun _ => a) s = a
  add : ∀ (F G : α → ℝ) s, K (fun x => F x + G x) s = K F s + K G s

def move (f : α → α) : Op α := fun F s => F (f s)

def coin (g : ℝ) (f h : α → α) : Op α :=
  fun F s => g * F (f s) + (1-g) * F (h s)

def draw [Fintype E] (w : E → ℝ) (f : E → α → α) : Op α :=
  fun F s => (∑ i, w i * F (f i s)) / (∑ i, w i)

def steps (K : Op α) : ℕ → Op α
  | 0 => id
  | n+1 => fun F => K (steps K n F)

def coeff (x : ℝ) (k : ℕ) := x^k / k.factorial

def series (x : ℝ) (K : Op α) : Op α :=
  fun F s => (∑' k, coeff x k * steps K k F s) / Real.exp x

def truncated (x : ℝ) (K : Op α) (n : ℕ) : Op α :=
  fun F s => (∑ k ∈ range (n+1), coeff x k * steps K k F s) /
    (∑ k ∈ range (n+1), coeff x k)

inductive Stage (α : Type) where
  | instant (K : Op α)
  | arc (x : ℝ) (K : Op α)

def Stage.sound : Stage α → Prop
  | .instant K => Law K
  | .arc x K => 0 ≤ x ∧ Law K

def Stage.exact : Stage α → Op α
  | .instant K => K
  | .arc x K => series x K

def Stage.approx (n : ℕ) : Stage α → Op α
  | .instant K => K
  | .arc x K => truncated x K n

def Stage.radius (n : ℕ) : Stage α → ℝ
  | .instant _ => 0
  | .arc x _ => coeff x (n+1)

abbrev Plan (α : Type) := List (Stage α)

def sound (p : Plan α) := ∀ d ∈ p, d.sound

def exactPlan (p : Plan α) : Op α := fun F => p.foldr Stage.exact F

def approxPlan (n : ℕ) (p : Plan α) : Op α := fun F => p.foldr (Stage.approx n) F

def budget (n : ℕ) (p : Plan α) := (p.map (Stage.radius n)).sum

end
end LinkedNetwork
