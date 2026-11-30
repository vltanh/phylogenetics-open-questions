import MidpointMST.Defs

open scoped BigOperators

namespace MidpointMST

theorem midpoint_distance (r t h : ℝ) :
    max (h + t) (h + (2 * r - t)) = h + r + |t - r| := by
  by_cases ht : t ≤ r
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem noBlocker_iff_lightCut {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ LightCut d x y := by
  constructor
  · intro h
    refine ⟨fun z => d x z ≤ d y z, ?_, ?_, ?_⟩
    · rw [hdiag x, hsym y x]
      exact le_of_lt hpos
    · rw [hdiag y]
      exact not_le_of_gt hpos
    · intro u v hu hv
      have hv' : d y v < d x v := lt_of_not_ge hv
      have h1 : d x y ≤ d y u := by
        simpa only [max_eq_right hu] using h u
      have h2 : d x y ≤ d x v := by
        simpa only [max_eq_left (le_of_lt hv')] using h v
      have h3 : d x u + d v y < d x v + d y u := by
        rw [hsym v y]
        linarith
      have h4 := hf x v y u
      have h5 : d x v + d y u ≤ d x y + d v u :=
        (le_max_iff.mp h4).resolve_right (not_le_of_gt h3)
      rw [hsym v u] at h5
      linarith
  · rintro ⟨A, hx, hy, hcut⟩ z
    by_cases hz : A z
    · have h := hcut z y hz hy
      rw [hsym z y] at h
      exact h.trans (le_max_right _ _)
    · exact (hcut x z hx hz).trans (le_max_left _ _)

theorem lightCut_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X) :
    LightCut d x y ↔ ¬ ShortReach d (d x y) x y := by
  constructor
  · rintro ⟨A, hx, hy, hcut⟩ hreach
    have preserve : ∀ z, ShortReach d (d x y) x z → A z := by
      intro z hz
      unfold ShortReach at hz
      induction hz with
      | refl => exact hx
      | tail _ hstep ih =>
        by_contra hn
        exact (not_lt_of_ge (hcut _ _ ih hn)) hstep
    exact hy (preserve y hreach)
  · intro h
    refine ⟨ShortReach d (d x y) x, Relation.ReflTransGen.refl, h, ?_⟩
    intro u v hu hv
    by_contra hn
    exact hv (Relation.ReflTransGen.tail hu (lt_of_not_ge hn))

theorem noBlocker_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ ¬ ShortReach d (d x y) x y := by
  exact (noBlocker_iff_lightCut d x y hsym hdiag hpos hf).trans
    (lightCut_iff_no_short_walk d x y)

theorem wordMass_eq_pow {I : Type*} [Fintype I] (a : I → ℕ) (n : ℕ) :
    wordMass a n = (∑ i, a i) ^ n := by
  induction n with
  | zero => simp [wordMass]
  | succ n ih =>
    simp only [wordMass, ih, ← Finset.sum_mul]
    rw [pow_succ']

theorem local_count_formula {I : Type*} [Fintype I] (a : I → ℕ) :
    (∏ i, a i) * wordMass a (Fintype.card I - 2) =
      (∏ i, a i) * (∑ i, a i) ^ (Fintype.card I - 2) := by
  rw [wordMass_eq_pow]

end MidpointMST
