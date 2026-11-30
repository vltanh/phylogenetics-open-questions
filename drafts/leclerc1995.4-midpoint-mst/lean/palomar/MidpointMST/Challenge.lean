import Mathlib

open scoped BigOperators

namespace MidpointMST

variable {X : Type*}

def FourPoint (d : X → X → ℝ) : Prop :=
  ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

def NoBlocker (d : X → X → ℝ) (x y : X) : Prop :=
  ∀ z, d x y ≤ max (d x z) (d y z)

def LightCut (d : X → X → ℝ) (x y : X) : Prop :=
  ∃ A : X → Prop, A x ∧ ¬ A y ∧
    ∀ u v, A u → ¬ A v → d x y ≤ d u v

def ShortReach (d : X → X → ℝ) (r : ℝ) (x y : X) : Prop :=
  Relation.ReflTransGen (fun u v => d u v < r) x y

def wordMass {I : Type*} [Fintype I] (a : I → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i, a i * wordMass a n

end MidpointMST

namespace MidpointMSTChallenge

open MidpointMST

theorem midpoint_distance (r t h : ℝ) :
    max (h + t) (h + (2 * r - t)) = h + r + |t - r| := by
  sorry

theorem noBlocker_iff_lightCut {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ LightCut d x y := by
  sorry

theorem lightCut_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X) :
    LightCut d x y ↔ ¬ ShortReach d (d x y) x y := by
  sorry

theorem noBlocker_iff_no_short_walk {X : Type*} (d : X → X → ℝ) (x y : X)
    (hsym : ∀ u v, d u v = d v u) (hdiag : ∀ u, d u u = 0)
    (hpos : 0 < d x y) (hf : FourPoint d) :
    NoBlocker d x y ↔ ¬ ShortReach d (d x y) x y := by
  sorry

theorem wordMass_eq_pow {I : Type*} [Fintype I] (a : I → ℕ) (n : ℕ) :
    wordMass a n = (∑ i, a i) ^ n := by
  sorry

theorem local_count_formula {I : Type*} [Fintype I] (a : I → ℕ) :
    (∏ i, a i) * wordMass a (Fintype.card I - 2) =
      (∏ i, a i) * (∑ i, a i) ^ (Fintype.card I - 2) := by
  sorry

end MidpointMSTChallenge
