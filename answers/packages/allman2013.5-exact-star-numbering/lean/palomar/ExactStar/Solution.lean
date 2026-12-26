module

public import ExactStar.Main

@[expose] public section
noncomputable section

namespace ExactStarChallenge
open ExactStar
open scoped BigOperators

/-- Section 3, finite MSC event construction. -/
theorem caterpillar_law_events (x y : ℝ) (t : Fin 15) :
    caterpillarLaw x y t = ∑ e, caterpillarEvent x y e *
      (rootKernel 3 (caterpillarForest e) t : ℝ) := by
  exact ExactStar.caterpillar_law_events x y t

/-- Section 3, finite MSC event construction. -/
theorem balanced_law_events (x y : ℝ) (t : Fin 15) :
    balancedLaw x y t = ∑ e, balancedEvent x y e *
      (rootKernel 3 (balancedForest e) t : ℝ) := by
  exact ExactStar.balanced_law_events x y t

/-- Section 3, event-law nonnegativity. -/
theorem laws_nonnegative (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∀ t, 0 ≤ caterpillarLaw x y t) ∧ (∀ t, 0 ≤ balancedLaw x y t) := by
  exact ExactStar.laws_nonnegative x y hx0 hx1 hy0 hy1

/-- Section 3, probability normalization. -/
theorem laws_normalized (x y : ℝ) :
    (∑ t, caterpillarLaw x y t) = 1 ∧ (∑ t, balancedLaw x y t) = 1 := by
  exact ExactStar.laws_normalized x y

/-- Sections 2-4, arbitrary taxon relabelling. -/
theorem accuracy_relabel (e : Equiv.Perm (Fin 4)) (p : Fin 15 → ℝ) (a : ℝ) :
    accuracyCRelabel e p a = accuracyC p a ∧ accuracyBRelabel e p a = accuracyB p a := by
  exact ExactStar.accuracy_relabel e p a

/-- Theorem 4, exact law for the three-locus witness. -/
theorem half_balanced_cast (t : Fin 15) :
    (halfBalancedLawQ t : ℝ) = balancedLaw (1/2) (1/2) t := by
  exact ExactStar.half_balanced_cast t

/-- Theorem 2, profilewise numbering cells. -/
theorem profile_cell_equality (r : Fin 7) (a b : ℝ) (i j : Fin 15)
    (ha : InCell r a) (hb : InCell r b) :
    caterpillarMass (profileTwo a i j) = caterpillarMass (profileTwo b i j) ∧
      balancedMass (profileTwo a i j) = balancedMass (profileTwo b i j) := by
  exact ExactStar.profile_cell_equality r a b i j ha hb

/-- Theorem 2, exact caterpillar success polynomials. -/
theorem accuracyC_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyC (caterpillarLaw x y) a = riskC r x y := by
  exact ExactStar.accuracyC_eq r a x y ha

/-- Theorem 2, exact balanced success polynomials. -/
theorem accuracyB_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyB (balancedLaw x y) a = riskB r x y := by
  exact ExactStar.accuracyB_eq r a x y ha

/-- Theorem 1(1), arbitrary-profile balanced equality. -/
theorem balanced_profile_equality (i j : Fin 15) :
    (1/3 : ℝ)*balancedMass (profileTwo (1/4) i j) +
      (2/3 : ℝ)*balancedMass (profileTwo (3/4) i j) =
        balancedMass (profileTwo (1/2) i j) := by
  exact ExactStar.balanced_profile_equality i j

/-- Equation (2), eight-term iid caterpillar certificate. -/
theorem arbitrary_law_gain (p : Fin 15 → ℝ) :
    mixedC p (1/3)-accuracyC p (1/2) =
      (-2*p 0*p 5-2*p 0*p 9+p 0*p 13+p 0*p 14+2*p 1*p 3+2*p 1*p 7-
        p 2*p 12-p 6*p 12)/3 := by
  exact ExactStar.arbitrary_law_gain p

/-- Theorem 1, exact MSC gain. -/
theorem mixture_caterpillar_gap (x y : ℝ) :
    mixedC (caterpillarLaw x y) (1/3) - accuracyC (caterpillarLaw x y) (1/2) = catGain x y := by
  exact ExactStar.mixture_caterpillar_gap x y

/-- Theorem 1 proof, complete balanced mixture gap. -/
theorem mixture_balanced_gap (x y w : ℝ) :
    mixedB (balancedLaw x y) w - accuracyB (balancedLaw x y) (1/2) =
      (1/3-w) * (2*x*y*(6-5*x)*(6-5*y)/81) := by
  exact ExactStar.mixture_balanced_gap x y w

/-- Theorem 1, uniform two-locus improvement. -/
theorem universal_improvement (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    accuracyC (caterpillarLaw x y) (1/2) < mixedC (caterpillarLaw x y) (1/3) ∧
    accuracyB (balancedLaw x y) (1/2) = mixedB (balancedLaw x y) (1/3) := by
  exact ExactStar.universal_improvement x y hx0 hx1 hy0 hy1

/-- Theorem 1, quantitative gain lower bound. -/
theorem catGain_lower_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x*y/81*((1-x)+2*y*(1-y)) ≤ catGain x y := by
  exact ExactStar.catGain_lower_bound x y hx0 hx1 hy0 hy1

/-- Theorem 1(2), unique universal mixing weight. -/
theorem unique_mixture_weight (w : ℝ)
    (hdom : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      accuracyC (caterpillarLaw x y) (1/2) ≤ mixedC (caterpillarLaw x y) w ∧
      accuracyB (balancedLaw x y) (1/2) ≤ mixedB (balancedLaw x y) w) : w = 1/3 := by
  exact ExactStar.unique_mixture_weight w hdom

/-- Theorem 1(3), no alternative fixed numbering dominates. -/
theorem no_fixed_improvement (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne : a ≠ 1/2) :
    accuracyC (caterpillarLaw (1/2) (1/2)) a < accuracyC (caterpillarLaw (1/2) (1/2)) (1/2) ∨
    accuracyB (balancedLaw (1/2) (1/2)) a < accuracyB (balancedLaw (1/2) (1/2)) (1/2) ∨
    accuracyC (caterpillarLaw (99/100) (99/100)) a <
      accuracyC (caterpillarLaw (99/100) (99/100)) (1/2) := by
  exact ExactStar.no_fixed_improvement a ha0 ha1 hne

/-- Theorem 3, all caterpillar maximizers. -/
theorem optimal_caterpillar_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyC (caterpillarLaw x y) a = max (riskC 1 x y) (riskC 5 x y) ↔
      (InCell 1 a ∧ catBoundary x y ≤ 0) ∨ (InCell 5 a ∧ 0 ≤ catBoundary x y) := by
  exact ExactStar.optimal_caterpillar_iff x y a hx0 hx1 hy0 hy1 ha0 ha1

/-- Theorem 3, all balanced maximizers. -/
theorem optimal_balanced_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyB (balancedLaw x y) a = max (riskB 0 x y) (riskB 5 x y) ↔
      (a = 0 ∧ balBoundary x y ≤ 0) ∨ (1/2 < a ∧ a < 1 ∧ 0 ≤ balBoundary x y) := by
  exact ExactStar.optimal_balanced_iff x y a hx0 hx1 hy0 hy1 ha0 ha1

/-- Theorem 4, exact failure at three loci. -/
theorem three_locus_boundary :
    (1/3 : ℚ)*balancedThreeQ (1/4)+(2/3 : ℚ)*balancedThreeQ (3/4)-balancedThreeQ (1/2) =
      -3619/93312 := by
  exact ExactStar.three_locus_boundary

end ExactStarChallenge
