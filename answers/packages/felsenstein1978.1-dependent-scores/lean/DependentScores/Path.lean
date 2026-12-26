module
public import DependentScores.Process
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {A : Type} [AddZeroClass A]

def path (K : X → X → ℝ) (p : X → ℝ) (g : X → A) : ℕ → (A → X → ℝ) → ℝ
  | 0, f => ∑ x, p x * f 0 x
  | n+1, f => path K p g n (fun s x => ∑ y, K x y * f (s+g x) y)

def risk {I : Type} (K : X → X → ℝ) (p : X → ℝ) (g : X → I → ℝ) (n : ℕ) :=
  path K p g n (fun s _ => if ∃ i, s i < 1 then 1 else 0)

def oneRisk (K : X → X → ℝ) (p g : X → ℝ) (n : ℕ) :=
  path K p g n (fun s _ => if s < 1 then 1 else 0)

def hiddenKernel {Y : Type} (K : X → X → ℝ) (e : X → Y → ℝ) (u v : X × Y) :=
  K u.1 v.1 * e v.1 v.2

def mixed {Y : Type} (p : X → ℝ) (e : X → Y → ℝ) (u : X × Y) := p u.1 * e u.1 u.2

end DependentScores
