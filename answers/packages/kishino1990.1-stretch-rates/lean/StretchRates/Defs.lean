module
public import Mathlib
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I A V : Type}

def Law [Fintype I] (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def binary (r t : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + Real.exp (-r*t))/2 else (1 - Real.exp (-r*t))/2

def discord (r t : ℝ) : ℝ := (1 - Real.exp (-r*t))/2

def constantMass (g : Bool ⊕ V → ℝ) := g (.inl true) + g (.inl false)

def report (g : Bool ⊕ V → ℝ) (a : A → ℝ) : A ⊕ V → ℝ
  | .inl x => constantMass g * a x
  | .inr y => g (.inr y)

def switch (w : I → ℝ) (b : ℝ) (i j : I) : ℝ :=
  (if i = j then b else 0) + (1-b) * w j

def observe (p : I → ℝ) (i : I) (x : Bool) := if x then p i else 1 - p i

variable [Fintype I]

def mean (w x : I → ℝ) : ℝ := ∑ i, w i * x i

def update (w : I → ℝ) (b : ℝ) (p x : I → ℝ) : I → ℝ :=
  fun j => b * (p j * x j) + (1-b) * mean p x * w j

def paths (w : I → ℝ) (b : ℝ) : List (I → ℝ) → I → ℝ
  | [], _ => 1
  | x :: xs, i => x i * ∑ j, switch w b i j * paths w b xs j

def forward (w : I → ℝ) (b : ℝ) : (I → ℝ) → List (I → ℝ) → ℝ
  | p, [] => ∑ i, p i
  | p, x :: xs => forward w b (update w b p x) xs

def score (w : I → ℝ) (b : ℝ) (e : I → A → ℝ) (xs : List A) :=
  forward w b w (xs.map fun x i => e i x)

def moment (w p : I → ℝ) (k : ℕ) := mean w (fun i => p i ^ k)

def run (w p : I → ℝ) (b : ℝ) (n : ℕ) :=
  mean w (paths w b (List.replicate n p))

def lag (w p : I → ℝ) (b : ℝ) :=
  mean w (paths w b [p,fun _ => 1,p])

def variance (w p : I → ℝ) := moment w p 2 - mean w p ^ 2

def atom (w p : I → ℝ) (x : ℝ) := ∑ i, if p i = x then w i else 0

def segProb (ρ : ℝ) (f : A → ℝ) (blocks : List A) : ℝ :=
  ρ * (1-ρ)^(blocks.length-1) * (blocks.map f).prod

def segment (w : I → ℝ) (L : A → I → ℝ) (u : A) :=
  mean w (L u)

def visible (ρ e : ℝ) (f : A → ℝ) (blocks : List A) : ℝ :=
  segProb ρ f blocks / (1 - (1-ρ) * e)^(blocks.length+1)

end StretchRates
