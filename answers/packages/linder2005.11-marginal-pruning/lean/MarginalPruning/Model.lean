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
