module
public import PathAdequacy.Stats
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

def fisherCoeff (K D U y : ℕ) : ℝ := (K.choose y : ℝ) * D.choose (U-y)

def fisherLaw (K D U : ℕ) (a b : ℝ) (y : ℕ) :=
  fisherCoeff K D U y * b^y * (1-b)^(K-y) * a^(U-y) * (1-a)^(D-(U-y))

def fisherRef (K D U y : ℕ) : ℝ := fisherCoeff K D U y * 3^y * 2^(K-y)

def bino (N : ℕ) (p : ℝ) (i : ℕ) : ℝ := (N.choose i : ℝ) * p^i * (1-p)^(N-i)

def normTilt (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) (k : ℕ) :=
  s^k * ((∑ r ∈ S, b r) / ∑ r ∈ S, b r * s^r)

inductive Walk {n : ℕ} (step : Finset (Fin n) → Fin n → ℝ → ℝ) (start : ℝ) :
    Finset (Fin n) → ℝ → Prop
  | nil : Walk step start ∅ start
  | extend {S : Finset (Fin n)} {x : ℝ} {i : Fin n} :
    i ∉ S → Walk step start S x → Walk step start (insert i S) (step S i x)

end PathAdequacy
