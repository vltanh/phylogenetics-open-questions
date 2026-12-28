module
public import QuartetGeometry.Results
public section
namespace QuartetGeometryChallenge
open QuartetGeometry

/-- Lemma 2 (XOR on a shell). -/
theorem shell_translation {n : ℕ} (i j : Fin n) (hij : i < j)
    (q : Fin n → Bool) (hq : shell j q) :
    ∃ e : {p // shell i p} ≃ {p // shell i p},
      ∀ p, (e p).val = toggle p.val q := by
  exact QuartetGeometry.shell_translation i j hij q hq

/-- Section 4 (single-quartet deficit). -/
theorem local_deficit (ab cd ac ad bc bd : ℝ) :
    4-localObjective ab cd ac ad bc bd =
      ((2-2*ab)+(2-2*cd))/2+
      ((2+2*ac)+(2+2*ad)+(2+2*bc)+(2+2*bd))/4 := by
  exact QuartetGeometry.local_deficit ab cd ac ad bc bd

/-- Section 4 (crossed antipodal placement). -/
theorem crossed_placement :
    localObjective (-1) (-1) 1 (-1) (-1) 1 = -2 := by
  exact QuartetGeometry.crossed_placement

/-- Lemma 3 (boundary mixtures). -/
theorem boundary_mixtures (a b c : ℝ) :
    (2 * coeff c a b + coeff b a c) / 3 = c-a ∧
    (2 * coeff b a c + coeff a b c) / 3 = b-c := by
  exact QuartetGeometry.boundary_mixtures a b c

/-- Lemma 3 (telescoping sums). -/
theorem telescoping (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, delta f i = f k - f 0 := by
  exact QuartetGeometry.telescoping f k

/-- Lemma 3 (every scalar coefficient). -/
theorem zero_coefficients (d : ℕ → ℕ → ℝ) (k : ℕ) :
    interior k d + boundary k d = 0 := by
  exact QuartetGeometry.zero_coefficients d k

/-- Lemma 4 (all colors). -/
theorem color_fiber {G : Type*} [AddCommGroup G] (s : G) :
    Nonempty ((G × G × G) ≃ {q : Colors G // colorSum q = s}) := by
  exact QuartetGeometry.color_fiber s

/-- Lemma 4 (two fixed colors). -/
theorem fixed_pair_fiber {G : Type*} [AddCommGroup G] (a b s : G) :
    Nonempty (G ≃ {p : G × G // a + b + p.1 + p.2 = s}) := by
  exact QuartetGeometry.fixed_pair_fiber a b s

/-- Lemma 3 (profile scores). -/
theorem witness_scores (k : ℝ) :
    xScore k = k^2 + k*(1/3) ∧
    yScore k = (2*k)/3 + (2*k)/3 ∧
    total k = k^2+2*k+k := by
  exact QuartetGeometry.witness_scores k

/-- Theorem 1 (ratios). -/
theorem ratio_identities (k : ℝ) (hk : 0 < k) :
    yScore k / xScore k = 4/(3*k+1) ∧
    total k / (3*xScore k) = (k+3)/(3*k+1) := by
  exact QuartetGeometry.ratio_identities k hk

/-- Theorem 1 (deterministic limit). -/
theorem deterministic_limit (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, 0 < k ∧ yScore k / xScore k < e := by
  exact QuartetGeometry.deterministic_limit e he

/-- Theorem 1 (randomized limit). -/
theorem random_limit (e : ℝ) (he : 0 < e) :
    ∃ k : ℕ, 0 < k ∧ total k / (3*xScore k) < 1/3 + e := by
  exact QuartetGeometry.random_limit e he

/-- Theorem 1 (packing inequality). -/
theorem packing_bound (t y x r w score opt : ℝ)
    (ht : 0 < t) (hx : 0 < x) (hs : 0 ≤ score)
    (bad : score ≤ t*y + r*w) (good : t*x ≤ opt) :
    score/opt ≤ y/x + r*w/(t*x) := by
  exact QuartetGeometry.packing_bound t y x r w score opt ht hx hs bad good

/-- Proposition 5 (centroid separation). -/
theorem rounding_separation (eta : ℝ) (small : eta < 4/3) :
    eta < 4*(1-eta/2) := by
  exact QuartetGeometry.rounding_separation eta small

end QuartetGeometryChallenge
