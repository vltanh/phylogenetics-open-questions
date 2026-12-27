import QuartetCladeFit.Defs

set_option autoImplicit false

namespace QuartetCladeFitChallenge

open QuartetCladeFit

/-- Theorem 1. Exact closed model membership. -/
theorem exact_model_membership (T : Topology) (p : CladeVector) :
    (∃ x y, closedSquare x y ∧ p = model T x y) ↔
      closedSquare (affine T p).1 (affine T p).2 ∧
      p = model T (affine T p).1 (affine T p).2 := by
  sorry

/-- Theorem 2, semantic certificate. A feasible fit achieves the additive tolerance. -/
theorem near_fit_exists (z : CladeVector) (tau : ℝ) (htau : 0 < tau) :
    ∃ out, NearFit z tau out := by
  sorry

/-- Lemma 1, STAR separation against the full closed rival models. -/
theorem star_separates (T : Topology) (x y : ℝ) (h : closedSquare x y) :
    Separates T (model T x y) (starGap x y / 4) := by
  sorry

/-- Lemma 1, sharper caterpillar gap. -/
theorem caterpillar_separates (T : Topology) (hc : T.1 = .caterpillar)
    (x y : ℝ) (h : closedSquare x y) :
    Separates T (model T x y) (caterpillarGap x y) := by
  sorry

/-- Theorem 3, deterministic recovery. -/
theorem recovers_with_margin (T : Topology) (x y eps tau margin : ℝ)
    (hxy : closedSquare x y) (hmargin : Separates T (model T x y) margin)
    (hgap : 2*eps + tau < margin) (z : CladeVector)
    (herror : residual z (model T x y) ≤ eps)
    (out : Fit) (hout : NearFit z tau out) :
    treeClades out.topology = treeClades T := by
  sorry

/-- Theorem 3, concentration for a fit from iid rooted gene trees. -/
theorem recovers_with_probability (m : ℕ) (hm : 0 < m) (T : Topology)
    (x y eps tau margin : ℝ) (hxy : closedSquare x y) (heps : 0 < eps)
    (hmargin : Separates T (model T x y) margin) (hgap : 2*eps + tau < margin)
    (weight : Topology → ℝ) (hweight : IsLaw weight)
    (hmean : means weight = model T x y)
    (estimate : CladeVector → Fit) (hfit : ∀ z, NearFit z tau (estimate z)) :
    1 - 20 * Real.exp (-2 * (m : ℝ) * eps^2) ≤
      iidProb weight (fun sample : Sample m =>
        treeClades (estimate (empirical sample)).topology = treeClades T) := by
  sorry

/-- Theorem 4. A paired finite-sample comparison on the caterpillar rectangle. -/
theorem rectangle_fit_beats_greedy (m : ℕ) (hm : 0 < m) (T : Topology)
    (hc : T.1 = .caterpillar) (x y : ℝ)
    (hx : 9/10 ≤ x ∧ x ≤ 19/20) (hy : 24/25 ≤ y ∧ y ≤ 97/100)
    (weight : Topology → ℝ) (hweight : IsLaw weight)
    (hmean : means weight = model T x y)
    (estimate : CladeVector → Fit) (hfit : ∀ z, NearFit z (1/4000) (estimate z))
    (order : CladeVector → List Clade) (horder : ∀ z, SortedAll z (order z)) :
    1 - 20 * Real.exp (-(m : ℝ) / 20000) ≤
      iidProb weight (fun sample : Sample m =>
        treeClades (estimate (empirical sample)).topology = treeClades T ∧
        greedy (order (empirical sample)) ≠ treeClades T) := by
  sorry

end QuartetCladeFitChallenge
