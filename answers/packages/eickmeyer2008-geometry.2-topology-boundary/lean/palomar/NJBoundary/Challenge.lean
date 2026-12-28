module
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace NJBoundary

/-- The NJ criterion, with the two row sums supplied explicitly. -/
def qValue (m d ra rb : ℝ) : ℝ := (m-2)*d-ra-rb

/-- A cherry choice contains the actual stage's pulled-back linear
    comparisons, represented abstractly by their evaluations. -/
structure Choice (V : Type*) where
  compatible : Bool
  rows : List (V → ℝ)

def legal {V : Type*} (x : V) : List (Choice V) → Prop
  | [] => True
  | c :: t => (∀ h ∈ c.rows, 0 ≤ h x) ∧ legal x t

def hasBad {V : Type*} : List (Choice V) → Prop
  | [] => False
  | c :: t => c.compatible = false ∨ hasBad t

def firstBad {V : Type*} : List (Choice V) → List (Choice V)
  | [] => []
  | c :: t => if c.compatible then c :: firstBad t else [c]

def squaredNorm {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  ∑ i, (v i)^2

/-- Squared normal length from the fixed orthogonal component, the total
    free-block length, and the total of the collapsed free components. -/
def normAt (c v collapsed : ℝ) : ℝ := c+v-(3/4)*collapsed

end NJBoundary
-- END SHARED DEFINITIONS

namespace NJBoundaryChallenge
open NJBoundary

/-- Theorem 1 (pendant shift). -/
theorem pendant_invariance (m d ra rb bi bj total : ℝ) :
    qValue m (d+bi+bj) (ra+(m-2)*bi+total) (rb+(m-2)*bj+total) =
      qValue m d ra rb - 2*total := by
  sorry

/-- Theorem 1 (strict split direction). -/
theorem strict_cherry (m : ℝ) (hm : 4 < m) :
    -2*(m-2) < -4 ∧ -2*(m-2) < -2 := by
  sorry

/-- Theorem 1 (first bad prefix remains legal). -/
theorem first_bad_legal {V : Type*} (x : V) (p : List (Choice V)) (h : legal x p) :
    legal x (firstBad p) := by
  sorry

/-- Theorem 1 (first bad extraction). -/
theorem first_bad_detects {V : Type*} (p : List (Choice V)) :
    hasBad (firstBad p) ↔ hasBad p := by
  sorry

/-- Theorem 1 (frontier bound). -/
theorem frontier_bound (upper remaining truth : ℝ) (witness : truth ≤ upper)
    (cover : truth = upper ∨ remaining ≤ truth) :
    min upper remaining ≤ truth ∧ truth ≤ upper := by
  sorry

/-- Lemma 2 (averaging modulo pendant shifts). -/
theorem merge_barycenter (a b pa pb pz dab : ℝ) :
    ((a-pa-pz)+(b-pb-pz)-dab)/2 =
      (a+b)/2 - ((pa+pb+dab)/2) - pz := by
  sorry

/-- Lemma 2 (disjoint coordinate supports). -/
theorem disjoint_norm_add {I : Type*} [Fintype I] (k u : I → ℝ) (c : ℝ)
    (disjoint : ∀ i, k i * u i = 0) :
    squaredNorm (fun i => k i+c*u i) = squaredNorm k+c^2*squaredNorm u := by
  sorry

/-- Theorem 3 (squared normal). -/
theorem norm_decomposition (c all joined : ℝ) :
    c+(all-joined)+(1/2:ℝ)^2*joined = normAt c all joined := by
  sorry

/-- Theorem 3 (denominator bounds). -/
theorem norm_range (c v j : ℝ) (hj : 0 ≤ j) (hjv : j ≤ v) :
    c+v/4 ≤ normAt c v j ∧ normAt c v j ≤ c+v := by
  sorry

/-- Theorem 3 (binning error). -/
theorem bin_correction (q d h eps : ℝ) (hlo : d ≤ q) (hhi : q-d ≤ h)
    (herr : h ≤ eps*d) : d ≤ q ∧ q ≤ (1+eps)*d := by
  sorry

/-- Theorem 3 (squared-radius bracket). -/
theorem bin_bracket (m d dplus eps : ℝ) (hd : 0 < d) (hle : d ≤ dplus)
    (hr : dplus ≤ (1+eps)*d) :
    m^2/dplus ≤ m^2/d ∧ m^2/d ≤ (1+eps)*(m^2/dplus) := by
  sorry

/-- Corollary 4 (open-ball lower bound). -/
theorem union_lower (final prior rho : ℝ)
    (hold : ∀ r, r < final → r < prior → r ≤ rho) : min final prior ≤ rho := by
  sorry

/-- Corollary 4 (matching final witness). -/
theorem final_exact (final prior rho : ℝ) (early : final < prior)
    (safe : min final prior ≤ rho) (witness : rho ≤ final) : rho = final := by
  sorry

end NJBoundaryChallenge
