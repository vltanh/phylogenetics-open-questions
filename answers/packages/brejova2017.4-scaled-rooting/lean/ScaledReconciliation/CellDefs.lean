import ScaledReconciliation.PrefixDefs

/-! Exact scalar charts. Vertex charts have coordinate zero; edge charts are
open, so no forbidden leaf root is introduced at an endpoint. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace ScaledReconciliation

universe u

structure RootChart (ι : Type u) where
  base : ι → ℝ
  slope : ι → ℝ
  length : ℝ
  interior : Bool

def RootChart.height {ι : Type u} (C : RootChart ι) (x : ℝ) (i : ι) : ℝ :=
  C.base i + C.slope i * x

def RootChart.Admissible {ι : Type u} (C : RootChart ι) (x : ℝ) : Prop :=
  if C.interior then 0 < x ∧ x < C.length else x = 0

def RootChart.ScaledAdmissible {ι : Type u} (C : RootChart ι) (α z : ℝ) : Prop :=
  if C.interior then 0 < z ∧ z < α * C.length else z = 0

def CommonOffsets {ι : Type u} (G S : RootChart ι) (α x y : ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, α * G.height x i - S.height y i = c

def ReferenceEquations {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (α z y : ℝ) : Prop :=
  ∀ i, α * (G.base i - G.base i₀) + (G.slope i - G.slope i₀) * z
    - (S.slope i - S.slope i₀) * y = S.base i - S.base i₀

/-- The fold includes zero even when no off-diagonal leaf pair exists. -/
def dilationList : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => max (p.2 / p.1) (dilationList ps)

def PairDomination (pairs : List (ℝ × ℝ)) (α : ℝ) : Prop :=
  ∀ p ∈ pairs, p.2 ≤ α * p.1

def offDiagonalPairs (ι : Type u) [Fintype ι] [DecidableEq ι] : List (ι × ι) :=
  ((Finset.univ.toList : List ι).product Finset.univ.toList).filter (fun p => p.1 ≠ p.2)

def distancePairs {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ) : List (ℝ × ℝ) :=
  (offDiagonalPairs ι).map (fun p => (G.leafDistance p.1 p.2,
    S.leafDistance (μ p.1) (μ p.2)))

/-- Complete linear cell, including its root and positive-scale domain. -/
def LinearCell {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (pairs : List (ℝ × ℝ)) (α z y : ℝ) : Prop :=
  0 < α ∧ G.ScaledAdmissible α z ∧ S.Admissible y ∧
    ReferenceEquations G S i₀ α z y ∧ dilationList pairs ≤ α

end ScaledReconciliation
end
-- END SHARED DEFINITIONS
