import ShufflePOA.Defs

noncomputable section

open scoped Classical

namespace ShufflePOAChallenge

open ShufflePOA
open scoped BigOperators

variable {d n : ℕ}

/-- Section 2. The affine row scan computes the full local maximum. -/
theorem affine_scan_is_local_optimum (g : Model d n) (x : List (Fin d)) :
    IsGreatest (localScoreSet g x) (localScore g x) := by
  sorry

/-- Section 3. The multinomial count counts distinct words once each. -/
theorem multinomial_is_orbit_size (b : Counts d) :
    completions b = (orbit b).length := by
  sorry

/-- Theorem 1. First-hit completion counting gives the exact upper tail. -/
theorem first_hit_count (g : Model d n) (b : Counts d) (t : ℤ) (ht : 0 ≤ t) :
    hitCount g b t = ((orbit b).filter fun x => decide (t ≤ localScore g x)).length := by
  sorry

/-- Theorem 1. The surviving count vector and two stored arrays give a finite state bound. -/
theorem surviving_state_card (b : Counts d) (t : ℕ) :
    Fintype.card ((∀ a : Fin d, Fin (b a + 1)) × (Fin n → Fin t) × (Fin n → Fin t)) =
      t ^ (2 * n) * ∏ a, (b a + 1) := by
  sorry

/-- Theorem 2. The composition ceiling bounds the score of every suffix continuation. -/
theorem composition_ceiling (g : Model d n) («prefix» suffix : List (Fin d)) :
    localScore g («prefix» ++ suffix) ≤ max (localScore g «prefix»)
      (suffixCeiling g (counts suffix) (scan g «prefix» (zeroRow n)).1) := by
  sorry

/-- Theorem 3. The complement of a threshold-two tail counts Hamiltonian orders. -/
theorem forbidden_adjacency_count (g : Model d n) (label : Fin n → Fin d)
    (edge : Fin d → Fin d → Bool)
    (twoVerticesOnly : ∀ u v w, u ∈ g.pred v → v ∈ g.pred w → False)
    (scoreByLabel : ∀ v a, g.score v a = if a = label v then 1 else -3)
    (gapCosts : g.openI = 3 ∧ g.extendI = 3 ∧ g.openD = 3 ∧ g.extendD = 3)
    (edgeEncoding : ∀ u v, u ≠ v →
      (edge u v = false ↔ ∃ s t, s ∈ g.pred t ∧ label s = u ∧ label t = v)) :
    hitCount g (fun _ => 1) 2 +
      ((orbit (fun _ : Fin d => 1)).filter fun x =>
        (x.zip (x.drop 1)).all fun uv => edge uv.1 uv.2).length = d.factorial := by
  sorry

/-- Section 5. Upper ranks with ties are superuniform under the finite shuffle null. -/
theorem shuffle_upper_rank (g : Model d n) (b : Counts d) (α : ℚ)
    (hα : 0 ≤ α) (hα' : α < 1) :
    (((orbit b).filter fun x =>
      decide (tailFraction g b (localScore g x) ≤ α)).length : ℚ) ≤
      α * completions b := by
  sorry

/-- Section 5. The extra alignment offset implements the cutoff. -/
theorem adjusted_positive_iff (g : Model d n) (x : List (Fin d)) (t : ℤ) :
    0 < adjustedOptimum g x t ↔ t ≤ localScore g x := by
  unfold adjustedOptimum
  omega

end ShufflePOAChallenge
