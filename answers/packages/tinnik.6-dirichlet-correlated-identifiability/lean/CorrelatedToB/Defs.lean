import Mathlib

/-!
Concrete finite routing and first-merger programs. Source-reviewed draft;
Lean elaboration, the kernel, Comparator, and NanoDa have not been run.
-/

-- BEGIN SHARED DEFINITIONS
namespace CorrelatedToB

def base (γ : ℝ) (b : Bool) : ℝ := if b then γ else 1 - γ

/-- Pólya predictive probability after `c₀` false and `c₁` true draws. -/
noncomputable def draw (γ ρ : ℝ) (c₀ c₁ : ℕ) (b : Bool) : ℝ :=
  if c₀ + c₁ = 0 then base γ b else
    ((1 - ρ) * base γ b + ρ * (if b then (c₁ : ℝ) else c₀)) /
      (1 + ((c₀ : ℝ) + (c₁ : ℝ) - 1) * ρ)

noncomputable def routeWeight (γ ρ : ℝ) (c₀ c₁ : ℕ) : List Bool → ℝ
  | [] => 1
  | false :: w => draw γ ρ c₀ c₁ false * routeWeight γ ρ (c₀ + 1) c₁ w
  | true :: w => draw γ ρ c₀ c₁ true * routeWeight γ ρ c₀ (c₁ + 1) w

noncomputable def completionMass (γ ρ : ℝ) (c₀ c₁ : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => draw γ ρ c₀ c₁ false * completionMass γ ρ (c₀ + 1) c₁ n +
      draw γ ρ c₀ c₁ true * completionMass γ ρ c₀ (c₁ + 1) n

def pairTopology (i j : Fin 4) : Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0 else
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 2

def Distinct4 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- An unrolled quartet computation. A `coal` node has one continuation for
survival and one for each of the unordered pairs of its `k` lineages. A `route`
node is one explicit Pólya draw. Leaf values are event indicators or root
completion probabilities. -/
inductive Program (σ : Type*) where
  | leaf (r : ℝ)
  | route (parameter : σ) (ρ : ℝ) (c₀ c₁ : ℕ)
      (left right : Program σ)
  | coal (parameter : σ) (k : ℕ) (survive : Program σ)
      (merge : Fin (k.choose 2) → Program σ)
  | mixture (m : ℕ) (weight : Fin m → ℝ) (branch : Fin m → Program σ)

noncomputable def value {σ : Type*} (θ : σ → ℝ) : Program σ → ℝ
  | .leaf r => r
  | .route a ρ c₀ c₁ left right =>
      draw (θ a) ρ c₀ c₁ false * value θ left +
      draw (θ a) ρ c₀ c₁ true * value θ right
  | .coal a k survive merge =>
      if k.choose 2 = 0 then value θ survive else
        (θ a) ^ (k.choose 2) * value θ survive +
          (1 - (θ a) ^ (k.choose 2)) / (k.choose 2 : ℝ) *
            ∑ j, value θ (merge j)
  | .mixture _ weight branch => ∑ j, weight j * value θ (branch j)

noncomputable def drawPoly {σ : Type*} (a : σ) (ρ : ℝ) (c₀ c₁ : ℕ)
    (b : Bool) : MvPolynomial σ ℝ :=
  let g : MvPolynomial σ ℝ := if b then MvPolynomial.X a else 1 - MvPolynomial.X a
  if c₀ + c₁ = 0 then g else
    MvPolynomial.C (1 / (1 + ((c₀ : ℝ) + (c₁ : ℝ) - 1) * ρ)) *
      (MvPolynomial.C (1 - ρ) * g +
        MvPolynomial.C (ρ * (if b then (c₁ : ℝ) else c₀)))

noncomputable def polynomial {σ : Type*} : Program σ → MvPolynomial σ ℝ
  | .leaf r => MvPolynomial.C r
  | .route a ρ c₀ c₁ left right =>
      drawPoly a ρ c₀ c₁ false * polynomial left +
      drawPoly a ρ c₀ c₁ true * polynomial right
  | .coal a k survive merge =>
      if k.choose 2 = 0 then polynomial survive else
        MvPolynomial.X a ^ (k.choose 2) * polynomial survive +
          MvPolynomial.C (1 / (k.choose 2 : ℝ)) *
            (1 - MvPolynomial.X a ^ (k.choose 2)) *
              ∑ j, polynomial (merge j)
  | .mixture _ weight branch => ∑ j, MvPolynomial.C (weight j) * polynomial (branch j)

def UnitInterval (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def Valid {σ : Type*} : Program σ → Prop
  | .leaf r => UnitInterval r
  | .route _ ρ _ _ left right => UnitInterval ρ ∧ Valid left ∧ Valid right
  | .coal _ _ survive merge => Valid survive ∧ ∀ j, Valid (merge j)
  | .mixture _ weight branch =>
      (∀ j, 0 ≤ weight j) ∧ (∑ j, weight j) = 1 ∧ ∀ j, Valid (branch j)

def cutMix (a b q r t : ℝ) : Fin 3 → ℝ := ![
  t * (q + a) + (1 - t) * r,
  t * q + (1 - t) * (r + b),
  t * q + (1 - t) * r]

def GapAtLeast (v : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  δ ≤ |v 0 - v 1| ∧ δ ≤ |v 0 - v 2| ∧ δ ≤ |v 1 - v 2|

def Noncut (v : Fin 3 → ℝ) : Prop :=
  v 0 ≠ v 1 ∧ v 0 ≠ v 2 ∧ v 1 ≠ v 2

noncomputable def separationPolynomial {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := (P 0 - P 1) * (P 0 - P 2) * (P 1 - P 2)

end CorrelatedToB
-- END SHARED DEFINITIONS
