import Mathlib

open scoped BigOperators Matrix

namespace LogDetBias

noncomputable section

abbrev BasePair := Fin 4 × Fin 4

def jcSiteMass (s : ℝ) (b : BasePair) : ℝ :=
  if b.1 = b.2 then (1 + 3 * s) / 16 else (1 - s) / 16

def expectation {α : Type} [Fintype α] (n : ℕ) (mass : α → ℝ)
    (value : (Fin n → α) → ℝ) : ℝ :=
  ∑ y : Fin n → α, (∏ i : Fin n, mass (y i)) * value y

def binomialMean (n : ℕ) (p : ℝ) (a : ℕ → ℝ) : ℝ :=
  (Finset.range (n + 1)).sum fun k =>
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * a k

def realizePolynomial (n : ℕ) (b : Polynomial ℝ) (k : ℕ) : ℝ :=
  (Finset.range (n + 1)).sum fun j =>
    b.coeff j * (k.choose j : ℝ) / (n.choose j : ℝ)

def centeredLogDet (s : ℝ) : ℝ :=
  -3 * Real.log s

def gammaInverse (a lam : ℝ) : ℝ :=
  a * (Real.rpow lam (-(a⁻¹)) - 1)

def gammaLaplace (a t : ℝ) : ℝ :=
  Real.rpow (1 + t / a) (-a)

def rho (delta : ℝ) : ℝ :=
  (1 - Real.sqrt delta) / (1 + Real.sqrt delta)

def chebyshev (z : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => z
  | j + 2 => 2 * z * chebyshev z (j + 1) - chebyshev z j

def chebyshevLogApprox (n : ℕ) (delta : ℝ) : Polynomial ℝ :=
  let s := 1 - Polynomial.C (4 / 3 : ℝ) * Polynomial.X
  let z := Polynomial.C ((1 - delta)⁻¹) * (2 * s - Polynomial.C (1 + delta))
  let a := (1 + Real.sqrt delta) ^ 2 / 4
  Polynomial.C (-3 * Real.log a) + (Finset.range n).sum fun k =>
    Polynomial.C (6 * (-rho delta) ^ (k + 1) / (k + 1 : ℝ)) * chebyshev z (k + 1)

def k80FromRetentions (u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if i = j then (1 + u + 2 * v) / 4
    else if i.val / 2 = j.val / 2 then (1 + u - 2 * v) / 4
    else (1 - u) / 4

inductive SiteKind where
  | same
  | transition
  | transversion
  deriving DecidableEq, Fintype

def categoryMass (p q : ℝ) : SiteKind → ℝ
  | .same => 1 - p - q
  | .transition => p
  | .transversion => q

def transversionDeficit : SiteKind → ℝ
  | .transversion => 2
  | _ => 0

def pairedDeficit : SiteKind → ℝ
  | .transition => 2
  | .transversion => 1
  | .same => 0

def subsetPower {n : ℕ} (j : ℕ) (z : Fin n → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).powersetCard j).sum
    (fun members => members.prod z) / (n.choose j : ℝ)

def gammaCoefficient (a : ℝ) (j : ℕ) : ℝ :=
  a * (Finset.range j).prod (fun i => (i : ℝ) + a⁻¹) / (j.factorial : ℝ)

def gammaEstimate {n : ℕ} (a wU wV : ℝ) (degree : ℕ)
    (data : Fin n → SiteKind) : ℝ :=
  (Finset.range degree).sum fun k =>
    let j := k + 1
    gammaCoefficient a j *
      (wU * subsetPower j (transversionDeficit ∘ data)
       + wV * subsetPower j (pairedDeficit ∘ data))

def gammaTarget (a wU wV p q : ℝ) : ℝ :=
  wU * gammaInverse a (1 - 2 * q) + wV * gammaInverse a (1 - 2 * p - q)

def gammaTailRatio (a zMax : ℝ) (degree : ℕ) : ℝ :=
  zMax * max 1 (((degree : ℝ) + 1 + a⁻¹) / ((degree : ℝ) + 2))

end
end LogDetBias
