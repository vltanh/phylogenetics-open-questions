module

public import YangExactTriples.Defs

public section

namespace YangExactTriplesChallenge

open scoped BigOperators

theorem chart_exact (p : SitePoint) :
    inTriangle p ↔ ∃ x y : ℝ, 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 ∧ p = chart x y := by
  sorry

theorem chart_likelihood_order (n₀ m h k : ℕ) (p : SitePoint) (hp : inTriangle p)
    (hh : h ≤ k) (hk : k ≤ m) : score n₀ m h p ≤ score n₀ m k p := by
  sorry

theorem conditioning_identity (n₀ : ℕ) (n : Counts) (i : Cherry)
    (p : SitePoint) (hp : inTriangle p) (hpos : p.const < 1) :
    groupedCountsMass n₀ n p i =
      (Nat.choose (n₀ + total n) (total n) : ℝ) *
        p.const ^ n₀ * (1 - p.const) ^ total n *
        conditionalCountsMass n (p.favored / (1 - p.const)) i := by
  sorry

theorem total_countOn {m : ℕ} (w : Labels m) : total (countOn w) = m := by
  sorry

theorem uniform_tail_count (n₀ m : ℕ) (i : Cherry) (h : Option Cherry) (t : ℝ) :
    conditionalTail n₀ m i (1 / 3) h t =
      ((Finset.univ.filter fun w : Labels m => t ≤ ratio n₀ h (countOn w)).card : ℝ) /
        (3 : ℝ) ^ m := by
  sorry

theorem exact_star_size (n₀ m : ℕ) (α : ℝ) (ha : 0 ≤ α) (_hb : α ≤ 1) :
    rejectMass n₀ m 0 (1 / 3) none α ≤ α := by
  sorry

theorem star_profile_positive (n₀ m : ℕ) : 0 < starProfile n₀ m := by
  sorry

theorem profile_order_from_optimization (n₀ m : ℕ)
    (hopt : ∀ h ≤ m,
      IsGreatest {z : ℝ | ∃ p : SitePoint, inTriangle p ∧ z = score n₀ m h p}
        (exactProfile n₀ m h)) :
    MonotoneOn (exactProfile n₀ m) (Set.Iic m) := by
  sorry

theorem named_ratio_order (n₀ : ℕ) (i : Cherry) (old new : Counts)
    (htotal : total old = total new) (hfavored : old i ≤ new i)
    (hrivals : ∀ j ≠ i, new j ≤ old j)
    (hmono : MonotoneOn (exactProfile n₀ (total old)) (Set.Iic (total old))) :
    ratio n₀ (some i) new ≤ ratio n₀ (some i) old := by
  sorry

theorem named_tail_antitone_of_profile_order (n₀ m : ℕ) (i : Cherry) (t u v : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hmono : MonotoneOn (exactProfile n₀ m) (Set.Iic m)) :
    conditionalTail n₀ m i v (some i) t ≤ conditionalTail n₀ m i u (some i) t := by
  sorry

theorem uniformly_valid_cherry_of_profile_order (n₀ m : ℕ) (i : Cherry) (u α : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ α)
    (hmono : MonotoneOn (exactProfile n₀ m) (Set.Iic m)) :
    rejectMass n₀ m i u (some i) α ≤ α := by
  sorry

end YangExactTriplesChallenge
