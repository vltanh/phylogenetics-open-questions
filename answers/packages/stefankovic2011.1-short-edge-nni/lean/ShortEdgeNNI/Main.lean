import ShortEdgeNNI.Defs

open scoped Topology

open scoped BigOperators Classical
open Filter Set MeasureTheory

noncomputable section

namespace ShortEdgeNNI

/-- The second coefficient for the optimized homogeneous JC4 likelihood. -/
theorem next_coefficient {n : ℕ} (hn : 3 ≤ n) (truth T : Topology n)
    (α : Rates n) (splits : Edge n → Fin n → Bool)
    (hα : ∀ s, 0 < α s) (hs : ∀ s, displays truth s (splits s)) :
    let A := leading T α splits
    Tendsto (fun ε => (profileExpected T (pureLaw truth α ε) + Real.log 4 -
      A * ε * Real.log ε) / ε) (nhdsWithin 0 (Ioi 0))
      (𝓝 (nextScore T α splits - A * Real.log 3)) := by
  sorry

/-- Disjoint opposite-color paths give the product upper bound. -/
theorem cut_polynomial_path_bound {n : ℕ} (T : Topology n) (x : Fin n → Bool)
    (paths : Finset (Finset (Edge n))) (r : Rates n)
    (hr : ∀ e, 0 ≤ r e) (hp : crossesOnce T x paths) :
    cutPoly T x r ≤ pathProduct paths r := by
  sorry

/-- A simplex tangent gives a certified upper bound on the next coefficient. -/
theorem certificate_tangent {n : ℕ} (T : Topology n) (α : Rates n)
    (splits : Edge n → Fin n → Bool) (paths : Edge n → Finset (Finset (Edge n)))
    (x : Rates n) (A M : ℝ) (hA : A = leading T α splits) (hα : ∀ s, 0 < α s)
    (hx : ∀ e, 0 < x e) (hmass : ∑ e, x e = A)
    (hpaths : ∀ s, crossesOnce T (splits s) (paths s))
    (hgrad : ∀ e, (∑ s, α s * ∑ P ∈ (paths s).filter (fun P => e ∈ P),
      (∑ f ∈ P, x f)⁻¹) ≤ M) :
    nextScore T α splits ≤
      -A + (∑ s, α s * ∑ P ∈ paths s, Real.log (∑ e ∈ P, x e)) + A*(M-1) := by
  sorry

/-- The entire five-leaf plateau consists of the two crossed trees. -/
theorem five_plateau (T : Five) (hwrong : T.val ≠ referenceCore) :
    crossed T.val ↔ ¬ ∃ U : Five, coreNNI T.val U.val ∧
      coreMatches T.val < coreMatches U.val := by
  sorry

/-- The polynomial controlling the derivative after the Bernoulli profile. -/
theorem derivative_quadratic (a b c d w : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hw : w ∈ Ioo 0 1) :
    deriv (profile a b c d) w = 0 ↔ quad a b c d (1-w) = 0 := by
  sorry

/-- A sufficient strict improvement from the crossed tree. -/
theorem profile_strict (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : (c+b)*(d+b) < b*a) :
    ∃ w ∈ Ioo 0 1, profile a b c d 0 < profile a b c d w := by
  sorry

/-- Equal generating coefficients give equal crossed and neighbor maxima. -/
theorem equal_coefficients_tie (b : ℝ) (hb : 0 < b) :
    ∀ w ∈ Icc 0 1, profile (2*b) b b b w ≤ profile (2*b) b b b 0 := by
  sorry

/-- The five-leaf inequality gives strictly ordered ascending NNI moves. -/
theorem five_ascent (rep : Five → Topology 5) (hrep : ∀ T, realizes T (rep T))
    (truth : Five) (htruth : truth.val = referenceCore) (α : Rates 5) (hα : ∀ e, 0 < α e)
    (splits : Edge 5 → Leaf → Bool) (hs : ∀ s, displays (rep truth) s (splits s))
    (hstrict : strictFive α splits) (T : Five) (hT : T.val ≠ referenceCore) :
    ∃ U : Five, improves rep α splits T U := by
  sorry

/-- The strict five-leaf comparison transfers to the topology heat bath. -/
theorem five_heat_bath_limit (rep : Five → Topology 5)
    (hrep : ∀ T, realizes T (rep T)) (ρ : Five → Measure (Rates 5)) (hρ : priorsRegular ρ)
    (prior : Five → ℝ) (hprior : ∀ T, 0 < prior T)
    (truth : Five) (htruth : truth.val = referenceCore) (α : Rates 5)
    (hα : ∀ e, 0 < α e) (splits : Edge 5 → Leaf → Bool)
    (hs : ∀ s, displays (rep truth) s (splits s))
    (hstrict : strictFive α splits) :
    ∃ ε0 > 0, ∀ ε ∈ Ioo 0 ε0,
      Tendsto (fun N => sampleProbability (pureLaw (rep truth) α ε) (N := N)
        (fun data => ∀ start,
          let post := posterior rep ρ prior data
          tv (run post start 250) post ≤ 1/(2*Real.exp 1))) atTop (𝓝 1) := by
  sorry

end ShortEdgeNNI
