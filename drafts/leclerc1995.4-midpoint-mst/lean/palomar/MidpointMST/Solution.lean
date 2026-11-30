import MidpointMST.Main

open scoped BigOperators

namespace MidpointMSTChallenge

open MidpointMST

theorem midpoint_distance (r t h : ℝ) :
    max (h + t) (h + (2 * r - t)) = h + r + |t - r| := by
  exact MidpointMST.midpoint_distance r t h

theorem noBlocker_iff_lightCut {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ LightCut d x y := by
  exact MidpointMST.noBlocker_iff_lightCut d x y hsym hdiag hpos hf

theorem lightCut_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X) :
    LightCut d x y ↔ ¬ ShortReach d (d x y) x y := by
  exact MidpointMST.lightCut_iff_no_short_walk d x y

theorem noBlocker_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ ¬ ShortReach d (d x y) x y := by
  exact MidpointMST.noBlocker_iff_no_short_walk d x y hsym hdiag hpos hf

theorem wordMass_eq_pow {I : Type*} [Fintype I] (a : I → ℕ) (n : ℕ) :
    wordMass a n = (∑ i, a i) ^ n := by
  exact MidpointMST.wordMass_eq_pow a n

theorem local_count_formula {I : Type*} [Fintype I] (a : I → ℕ) :
    (∏ i, a i) * wordMass a (Fintype.card I - 2) =
      (∏ i, a i) * (∑ i, a i) ^ (Fintype.card I - 2) := by
  exact MidpointMST.local_count_formula a

end MidpointMSTChallenge
