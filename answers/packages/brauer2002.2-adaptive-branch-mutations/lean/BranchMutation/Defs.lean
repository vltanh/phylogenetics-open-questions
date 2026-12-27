import Mathlib

open scoped BigOperators Classical

namespace BranchMutation

noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ

def inner {d : ℕ} (v w : Point d) : ℝ :=
  ∑ j, v j * w j

def squaredLength {d : ℕ} (v : Point d) : ℝ :=
  inner v v

def supAbs {d : ℕ} (v : Point d) : ℝ :=
  (insert 0 (Finset.univ.image fun j => |v j|)).sup' (by simp) id

/-- The two Taylor bounds implied by the paper's Hessian bounds. -/
structure Basin {d : ℕ} (domain : Set (Point d)) (f : Point d → ℝ)
    (gradient : Point d → Point d) (optimum : Point d) (μ L : ℝ) : Prop where
  positive : 0 < μ
  ordered : μ ≤ L
  optimumMem : optimum ∈ domain
  stationary : gradient optimum = 0
  lower : ∀ x ∈ domain, ∀ y ∈ domain,
    f x + inner (gradient x) (y - x) - L * squaredLength (y - x) / 2 ≤ f y
  upper : ∀ x ∈ domain, ∀ y ∈ domain,
    f y ≤ f x + inner (gradient x) (y - x) - μ * squaredLength (y - x) / 2

def gap {d : ℕ} (f : Point d → ℝ) (optimum x : Point d) : ℝ :=
  f optimum - f x

def perturb {d : ℕ} (x : Point d) (j : Fin d) (delta : ℝ) : Point d :=
  fun i => if i = j then x i + delta else x i

def trial {d : ℕ} (x : Point d) (s : ℝ) (direction : Fin d × Bool) : Point d :=
  perturb x direction.1 (if direction.2 then s else -s)

def gain {d : ℕ} (f : Point d → ℝ) (x : Point d) (s : ℝ) : ℝ :=
  (insert 0 (Finset.univ.image fun direction => f (trial x s direction) - f x)).sup'
    (by simp) id

def feasibleTrials {d : ℕ} (domain : Set (Point d)) (x : Point d) (s : ℝ) : Prop :=
  ∀ direction, trial x s direction ∈ domain

def failedRadius (s G L : ℝ) : ℝ :=
  max (s / 4) (Real.sqrt (G / (2 * L)))

def failed {d : ℕ} (f : Point d → ℝ) (L : ℝ) (x : Point d) (s : ℝ) : Prop :=
  gain f x s < L * s ^ 2 / 2

def certificate (d : ℕ) (μ L s : ℝ) : ℝ :=
  (d : ℝ) * L ^ 2 * s ^ 2 / (2 * μ)

def batch {d : ℕ} (f : Point d → ℝ) (L : ℝ) (x y : Point d) (s t : ℝ) : Prop :=
  if failed f L x s then
    y = x ∧ t = failedRadius s (gain f x s) L
  else
    (∃ direction, y = trial x s direction ∧ f y - f x = gain f x s) ∧ t = s

def certified {d : ℕ} (f : Point d → ℝ) (μ L ε : ℝ) (x : Point d) (s : ℝ) : Prop :=
  failed f L x s ∧ certificate d μ L s ≤ ε

def trialBound (mutated : ℕ) (B μ ε : ℝ) : ℝ :=
  min 1 ((2 * B * Real.sqrt (2 * ε / μ)) ^ mutated)

def quartetEdges (j : Fin 5) : Fin 6 × Fin 6 :=
  match j.val with
  | 0 => (0, 4)
  | 1 => (1, 4)
  | 2 => (2, 5)
  | 3 => (3, 5)
  | _ => (4, 5)

def quartetState (tips : Fin 4 → Bool) (hidden : Bool × Bool) (j : Fin 6) : Bool :=
  if h : j.val < 4 then tips ⟨j.val, h⟩
  else if j.val = 4 then hidden.1 else hidden.2

def quartetProbability (fidelity : Point 5) (tips : Fin 4 → Bool) : ℝ :=
  ∑ hidden : Bool × Bool,
    (1 / 2 : ℝ) * ∏ j,
      let e := quartetEdges j
      (1 + (if quartetState tips hidden e.1 = quartetState tips hidden e.2 then 1 else -1) *
        fidelity j) / 2

def quartetCenter : Point 5 := fun _ => 1 / 2

def quartetDerivative (tips : Fin 4 → Bool) (j : Fin 5) : ℝ :=
  quartetProbability (Function.update quartetCenter j 1) tips -
    quartetProbability (Function.update quartetCenter j 0) tips

def quartetInformation (direction : Point 5) : ℝ :=
  ∑ tips : Fin 4 → Bool, (inner (quartetDerivative tips) direction) ^ 2 /
    quartetProbability quartetCenter tips

end

end BranchMutation
