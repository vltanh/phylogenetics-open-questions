module
public import DoubleHits.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

def response (q h l d : ℝ) (P : K → K → ℝ) (f : Bool → K → ℝ) (t : Bool) (k : K) :=
  if t then mix q (avg (P k) (start h f)) (start l f k)
  else start d f k

def value (q h l d : ℝ) (P : K → K → ℝ) (g : K → ℝ) : ℕ → Bool → K → ℝ
  | 0 => fun _ => g
  | n+1 => response q h l d P (value q h l d P g n)

def reduced (u r b : ℝ) (P : K → K → ℝ) (g : K → ℝ) : ℕ → (K → ℝ) × (K → ℝ)
  | 0 => (g,g)
  | n+1 =>
    let p := reduced u r b P g n
    let delta := fun k => avg (P k) p.2 - p.2 k
    (fun k => p.1 k + u * delta k, fun k => mix b (p.2 k) (p.1 k) + r * delta k)

def possible (N c h l : ℝ) := 1 < c ∧ 2*c ≤ N ∧ 0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ l ∧ l ≤ 1

end DoubleHits
