module

public import Mathlib

@[expose] public section

namespace MarginalPruning

open MeasureTheory
open scoped BigOperators

abbrev Word (m r : ℕ) := Fin m → Fin r
abbrev Kernel (m r : ℕ) := Matrix (Word m r) (Word m r) ℝ

structure Tree (n : ℕ) where
  parent : Fin n → Fin (n+1)
  increasing : ∀ e, parent e < e.succ

noncomputable def observe {m r : ℕ} (obs : Option (Word m r)) (x : Word m r) : ℝ := by
  classical
  exact match obs with
  | none => 1
  | some y => if x = y then 1 else 0

def siteWeight {m r : ℕ} (π : Fin r → ℝ) (x : Word m r) : ℝ :=
  ∏ j, π (x j)

def tensor {m r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Kernel m r :=
  fun x y => ∏ j, A (x j) (y j)

def applyKernel {m r : ℕ} (A : Kernel m r) (f : Word m r → ℝ) (x : Word m r) : ℝ :=
  ∑ y, A x y * f y

def stochastic {m r : ℕ} (A : Kernel m r) : Prop :=
  (∀ x y, 0 ≤ A x y) ∧ ∀ x, ∑ y, A x y = 1

noncomputable def expansion {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (obs : Fin (n+1) → Option (Word m r)) (K : Fin n → Kernel m r) : ℝ :=
  ∑ states : Fin (n+1) → Word m r,
    siteWeight π (states 0) *
    (∏ u, observe (obs u) (states u)) *
    (∏ e, K e (states (T.parent e)) (states e.succ))

def clip (v : ℝ) : ℝ := max 0 (min 1 v)

noncomputable def prune {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (obs : Fin (n+1) → Option (Word m r)) (K : Fin n → Kernel m r)
    (protect : ℝ → ℝ) : ℝ :=
  let update := fun (v : Fin (n+1)) (subtrees : Fin (n+1) → Word m r → ℝ) =>
    Function.update subtrees v (fun x =>
      observe (obs v) x *
        ∏ e ∈ Finset.univ.filter (fun e => T.parent e = v),
          protect (applyKernel (K e) (subtrees e.succ) x))
  let messages := (List.finRange (n+1)).foldr update (fun _ _ => 0)
  ∑ x, siteWeight π x * messages 0 x

noncomputable def average {m r : ℕ} (ν : Measure ℝ)
    (P : ℝ → Matrix (Fin r) (Fin r) ℝ) : Kernel m r :=
  fun x y => ∫ t, tensor (P t) x y ∂ν

def eigenSum {m r : ℕ} («λ» : Fin r → ℝ) (z : Word m r) : ℝ :=
  ∑ j, «λ» (z j)

noncomputable def laplace (ν : Measure ℝ) (u : ℝ) : ℝ :=
  ∫ t, Real.exp (-(t*u)) ∂ν

noncomputable def fromSpectrum {m r : ℕ} (U W : Matrix (Fin r) (Fin r) ℝ)
    (moment : Word m r → ℝ) : Kernel m r :=
  fun x y => ∑ z, tensor U x z * moment z * tensor W z y

def orthonormal {r : ℕ} (π : Fin r → ℝ) (U : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ a b, ∑ x, π x * U x a * U x b = if a = b then 1 else 0

def histogram {m r g : ℕ} (group : Fin m → Fin g) (x : Word m r) (i : Fin g) (a : Fin r) :
    ℕ :=
  (Finset.univ.filter (fun j => group j = i ∧ x j = a)).card

def groupSize {m g : ℕ} (group : Fin m → Fin g) (i : Fin g) : ℕ :=
  (Finset.univ.filter (fun j => group j = i)).card

noncomputable def coefficient {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (c d : Fin r → ℕ) : ℝ :=
  (∏ a, (∑ b, MvPolynomial.C (M a b) * MvPolynomial.X b) ^ c a :
      MvPolynomial (Fin r) ℝ).coeff (Finsupp.equivFunOnFinite.symm d)

def rationalKernel {m r : ℕ} (U W : Matrix (Fin r) (Fin r) ℚ)
    (α : ℚ) («λ» : Fin r → ℚ) (x y : Word m r) : ℚ :=
  ∑ z : Word m r,
    (∏ j, U (x j) (z j)) * (α / (α + ∑ j, «λ» (z j))) * (∏ j, W (z j) (y j))

noncomputable def rationalLikelihood {n m r : ℕ} (T : Tree n) (π : Fin r → ℚ)
    (obs : Fin (n+1) → Option (Word m r)) (U W : Fin n → Matrix (Fin r) (Fin r) ℚ)
    (α : Fin n → ℚ) («λ» : Fin n → Fin r → ℚ) : ℚ := by
  classical
  exact ∑ states : Fin (n+1) → Word m r,
    (∏ j, π (states 0 j)) *
      (∏ v, if obs v = none ∨ obs v = some (states v) then (1 : ℚ) else 0) *
      (∏ e, rationalKernel (U e) (W e) (α e) («λ» e) (states (T.parent e)) (states e.succ))

end MarginalPruning

namespace MarginalPruningChallenge

open MeasureTheory MarginalPruning
open scoped BigOperators

/-- Theorem 1. Independent edge lengths can be integrated before pruning. -/
theorem integratedPruning {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (obs : Fin (n+1) → Option (Word m r))
    (ν : Fin n → Measure ℝ) (prob : ∀ e, IsProbabilityMeasure (ν e))
    (P : Fin n → ℝ → Matrix (Fin r) (Fin r) ℝ)
    (meas : ∀ e a b, Measurable (fun t => P e t a b))
    (rows : ∀ e t, @stochastic 1 r (tensor (P e t))) :
    (∫ t : Fin n → ℝ, expansion T π obs (fun e => tensor (P e (t e))) ∂Measure.pi ν)
      = prune T π obs (fun e => average (ν e) (P e)) id := by
  sorry

/-- Theorem 1. The shared length produces one Laplace moment at each spectral sum. -/
theorem integratedSpectrum {m r : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (nonnegative : ∀ᵐ t ∂ν, 0 ≤ t)
    (P : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (U W : Matrix (Fin r) (Fin r) ℝ) («λ» : Fin r → ℝ)
    (rates : ∀ a, 0 ≤ «λ» a)
    (spectral : ∀ t ≥ 0, ∀ x y,
      P t x y = ∑ a, U x a * Real.exp (-(t*«λ» a)) * W a y) :
    @average m r ν P = fromSpectrum U W (fun z => laplace ν (eigenSum «λ» z)) := by
  sorry

/-- Theorem 2. Summing over a child histogram gives the stated coefficient product. -/
theorem histogramCoefficient {m r g : ℕ} (group : Fin m → Fin g)
    (M : Matrix (Fin r) (Fin r) ℝ) (x : Word m r) (d : Fin g → Fin r → ℕ)
    (valid : ∀ i, ∑ a, d i a = groupSize group i) :
    (∑ y ∈ Finset.univ.filter (fun y : Word m r => histogram group y = d), tensor M x y)
      = ∏ i, coefficient M (histogram group x i) (d i) := by
  sorry

/-- Corollary 3. Rational eigendata and exponential moments give a rational
likelihood, with CFN, JC69 and K2P as instances. -/
theorem exactExponentialPruning {n m r : ℕ} (T : Tree n) (π : Fin r → ℚ)
    (obs : Fin (n+1) → Option (Word m r))
    (U W : Fin n → Matrix (Fin r) (Fin r) ℚ) (α : Fin n → ℚ) (positive : ∀ e, 0 < α e)
    («λ» : Fin n → Fin r → ℚ) (nonnegative : ∀ e a, 0 ≤ «λ» e a) :
    (rationalLikelihood T π obs U W α «λ» : ℝ) =
      prune T (fun a => (π a : ℝ)) obs
        (fun e => fromSpectrum (fun a b => (U e a b : ℝ)) (fun a b => (W e a b : ℝ))
          (fun z => (α e : ℝ) / ((α e : ℝ) + eigenSum (fun a => («λ» e a : ℝ)) z))) id := by
  sorry

/-- Theorem 4. In the common stationary weighted norm, clipped pruning
accumulates at most the sum of the spectral errors. -/
theorem spectralError {n m r : ℕ} (T : Tree n) (π : Fin r → ℝ)
    (alphabet : 2 ≤ r) (sites : 1 ≤ m)
    (positive : ∀ a, 0 < π a) (normalized : ∑ a, π a = 1)
    (obs : Fin (n+1) → Option (Word m r))
    (U W : Fin n → Matrix (Fin r) (Fin r) ℝ)
    (orthogonal : ∀ e, orthonormal π (U e))
    (inverse : ∀ e, U e * W e = 1 ∧ W e * U e = 1)
    (moments estimates : Fin n → Word m r → ℝ) (δ : Fin n → ℝ)
    (unit : ∀ e z, 0 ≤ moments e z ∧ moments e z ≤ 1)
    (valid : ∀ e, stochastic (fromSpectrum (U e) (W e) (moments e)))
    (near : ∀ e z, |estimates e z - moments e z| ≤ δ e) :
    |prune T π obs (fun e => fromSpectrum (U e) (W e) (estimates e)) clip -
      prune T π obs (fun e => fromSpectrum (U e) (W e) (moments e)) id|
      ≤ ∑ e, δ e := by
  sorry

end MarginalPruningChallenge
