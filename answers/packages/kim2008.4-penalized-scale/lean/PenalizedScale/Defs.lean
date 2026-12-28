import Mathlib

open scoped BigOperators

noncomputable section

namespace PenalizedScale

def jc (q : ℕ) (z : ℝ) (a b : Fin q) : ℝ :=
  (if a = b then z else 0) + (1-z)/(q : ℝ)

def center {S : Type} [Fintype S] (w x : S → ℝ) : ℝ :=
  (∑ i, w i*x i)/(∑ i, w i)

def varianceSum {S : Type} [Fintype S] (w x : S → ℝ) : ℝ :=
  ∑ i, w i*(x i-center w x)^2

def centeredAt {S : Type} [Fintype S] (w x : S → ℝ) (m : ℝ) : ℝ :=
  ∑ i, w i*(x i-m)^2

def penalized {S E : Type} [Fintype S] [Fintype E] (w : S → ℝ)
    (ell : S → (E → ℝ) → ℝ) (γ : ℝ) (z : S → E → ℝ) : ℝ :=
  (∑ i, w i*ell i (z i)) - γ*(∑ e, varianceSum w (fun i => z i e))

def box {T : Type} (u : ℝ) (z : T → ℝ) : Prop := ∀ i, z i ∈ Set.Icc 0 u

def centerProfile {S : Type} [Fintype S]
    (w : S → ℝ) (f : S → ℝ → ℝ) (γ : ℝ) (x : S → ℝ) : ℝ :=
  (∑ i, w i * f i (x i)) - γ*varianceSum w x

def clip (u t : ℝ) : ℝ := max 0 (min u t)

def affineResponse (u r m γ : ℝ) : ℝ :=
  let l := 1+r*m
  clip u (m+r/(γ*(l+Real.sqrt (l^2+2*r^2/γ))))

def weightedBoxGap {S : Type} [Fintype S]
    (w x d : S → ℝ) (u : ℝ) : ℝ :=
  ∑ i, w i * max (d i*(u-x i)) (-d i*x i)

end PenalizedScale
