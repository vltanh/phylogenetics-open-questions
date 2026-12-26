module
public import FragmentRefinement.Noise

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

theorem anchor_error (x b L dL dR L' dL' dR' ε : ℝ)
    (eqL : dL = x + b) (eqR : dR = L - x + b)
    (path : |L' - L| ≤ ε) (left : |dL' - dL| ≤ ε) (right : |dR' - dR| ≤ ε) :
    |(dL' - dR' + L')/2 - x| ≤ 3*ε/2 ∧ |(dL' + dR' - L')/2 - b| ≤ 3*ε/2 := by
  rw [abs_le] at path left right
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem pair_error (x y d x' y' d' ε : ℝ)
    (left : |x' - x| ≤ 3*ε/2) (right : |y' - y| ≤ 3*ε/2) (dist : |d' - d| ≤ ε) :
    |(x' + y' - d')/2 - (x + y - d)/2| ≤ 2*ε := by
  rw [abs_le] at left right dist ⊢
  constructor <;> linarith

/-- The subtraction uses the distance from a separator vertex to a reference
leaf, obtained by the tripod formula on the incident directions. -/
theorem probe_error (a b c d a' b' c' d' ε : ℝ)
    (ha : |a' - a| ≤ ε) (hb : |b' - b| ≤ ε) (hc : |c' - c| ≤ ε)
    (hd : |d' - d| ≤ ε) :
    |(d' - (a' + b' - c')/2) - (d - (a + b - c)/2)| ≤ 5*ε/2 := by
  rw [abs_le] at ha hb hc hd ⊢
  constructor <;> linarith

theorem centroid_choice {I : Type*} (trueDir : I) (residual : I → ℝ)
    (d shared Δ ε : ℝ) (gap : Δ ≤ shared) (small : 5*ε < 2*Δ)
    (onBranch : |residual trueDir - (d - 2*shared)| ≤ 5*ε/2)
    (others : ∀ i, i ≠ trueDir → |residual i - d| ≤ 5*ε/2) :
    ∀ i, i ≠ trueDir → residual trueDir < residual i := by
  intro i di
  have hi := abs_le.mp (others i di)
  rw [abs_le] at onBranch
  linarith

end FragmentRefinement
