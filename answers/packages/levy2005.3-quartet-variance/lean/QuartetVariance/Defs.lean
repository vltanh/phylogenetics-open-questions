import Mathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace QuartetVariance

noncomputable section

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev Table (r : ℕ) := Fin r → Fin r → ℝ

def Symmetric {r : ℕ} (d : Table r) : Prop := ∀ i j, d i j = d j i

def degree {r : ℕ} (d : Table r) (i : Fin r) : ℝ :=
  ∑ j : Fin r, if i = j then 0 else d i j

def projectedSquare {r : ℕ} (d : Table r) : ℝ :=
  (∑ i : Fin r, ∑ j : Fin r, if i < j then (d i j)^2 else 0)
    - (∑ i : Fin r, (degree d i)^2) / ((r : ℝ) - 2)
    + (∑ i : Fin r, degree d i)^2 / (2 * ((r : ℝ) - 1) * ((r : ℝ) - 2))

def sumQuartetContrasts {r : ℕ} (d : Table r) : ℝ :=
  ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ e : Fin r,
    if a < b ∧ b < c ∧ c < e then
      let s₀ := d a b + d c e
      let s₁ := d a c + d b e
      let s₂ := d a e + d b c
      (s₀-s₁)^2 + (s₀-s₂)^2 + (s₁-s₂)^2
    else 0

def productTable {r : ℕ} (z : Vec r) : Table r := fun i j => z i * z j

def joinMembership {q : ℕ} (weight x y : ℝ) (z : Vec q) : Vec (q+1) :=
  Fin.cons (weight*x+(1-weight)*y) z

def indicator (a : Bool) : ℝ := if a then 1 else 0

def firstLoss {q N : ℕ} (v : Vec N) (x y : Fin N → Bool)
    (outside : Fin N → Fin q → Bool) (weight : ℝ) : ℝ :=
  ∑ r : Fin N, v r * projectedSquare
    (productTable (joinMembership weight (indicator (x r)) (indicator (y r))
      (fun i => indicator (outside r i))))

def exclusive {N : ℕ} (v : Vec N) (x y : Fin N → Bool) : ℝ :=
  ∑ r : Fin N, if x r = true ∧ y r = false then v r else 0

def anchor (q m : ℕ) : ℝ := ((m : ℝ)-2) / ((q : ℝ)-2)

def firstOptimum {q m N : ℕ} (v : Vec N) (x y : Fin N → Bool) : ℝ :=
  let a := exclusive v x y
  let b := exclusive v y x
  (anchor q m * a + (1-anchor q m) * b)/(a+b)

def cliqueStarScale (q m : ℕ) : ℝ :=
  let s := (m : ℝ)-1
  (((q : ℝ)-2)*s*((q : ℝ)-s))/((q : ℝ)*((q : ℝ)-1))

def entryCovariance {N : ℕ} (v a b c d : Vec N) : ℝ :=
  ∑ r : Fin N, v r * a r * b r * c r * d r

def splitCoefficient (total cA cB : ℝ) (a b : Bool) : ℝ :=
  if a = b then total - (if a then cA else cB) else total

def pendantCoefficient (total cA cB : ℝ) (a : Bool) : ℝ :=
  (total - (if a then cA else cB))/2

def winProbability (gap variance : ℝ) : ℝ :=
  ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 1))
    {z : Fin 3 → ℝ | Real.sqrt variance * (z 0 - z 1) < gap ∧
      Real.sqrt variance * (z 0 - z 2) < gap}).toReal

end

end QuartetVariance
