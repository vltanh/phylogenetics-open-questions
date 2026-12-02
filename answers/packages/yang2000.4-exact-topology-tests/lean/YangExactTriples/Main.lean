import YangExactTriples.Defs

open scoped BigOperators

namespace YangExactTriplesChallenge

theorem chart_exact (p : SitePoint) :
    inTriangle p ↔ ∃ x y : ℝ, 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 ∧ p = chart x y := by
  sorry

theorem analytic_profile (n₀ m h : ℕ) (hh : h ≤ m) :
    IsGreatest {x : ℝ | ∃ p : SitePoint, inTriangle p ∧ x = score n₀ m h p}
      (exactProfile n₀ m h) ∧
    IsGreatest {x : ℝ | ∃ p : SitePoint,
      inTriangle p ∧ p.favored = p.other ∧ x = score n₀ m h p}
      (starProfile n₀ m) := by
  sorry

theorem profile_positive_mono (n₀ m h k : ℕ) (hh : h ≤ k) (hk : k ≤ m) :
    0 < starProfile n₀ m ∧
    starProfile n₀ m ≤ exactProfile n₀ m h ∧
    exactProfile n₀ m h ≤ exactProfile n₀ m k := by
  sorry

theorem conditioning_identity (n₀ : ℕ) (n : Counts) (i : Cherry)
    (p : SitePoint) (hp : inTriangle p) (hpos : p.const < 1) :
    groupedCountsMass n₀ n p i =
      (Nat.choose (n₀ + total n) (total n) : ℝ) *
        p.const ^ n₀ * (1 - p.const) ^ total n *
        conditionalCountsMass n (p.favored / (1 - p.const)) i := by
  sorry

theorem named_tail_antitone (n₀ m : ℕ) (i : Cherry) (t u v : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    conditionalTail n₀ m i v (some i) t ≤
      conditionalTail n₀ m i u (some i) t := by
  sorry

theorem exact_star_size (n₀ m : ℕ) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    rejectMass n₀ m 0 (1 / 3) none α ≤ α := by
  sorry

theorem uniformly_valid_cherry (n₀ m : ℕ) (i : Cherry) (u α : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ α) (hb : α ≤ 1) :
    rejectMass n₀ m i u (some i) α ≤ α := by
  sorry

theorem rival_word_count (s r : ℕ) :
    (Finset.univ.filter
      (fun w : Fin s → Fin 2 =>
        r ≤ max ((Finset.univ.filter (fun k => w k = 0)).card)
          ((Finset.univ.filter (fun k => w k = 1)).card))).card = rivalCount s r := by
  sorry

theorem binomial_row_update (s r : ℕ) :
    binomialTail (s + 1) r =
      2 * binomialTail s r + (if r = 0 then 0 else Nat.choose s (r - 1)) := by
  sorry

theorem exact_rows_count (n₀ m : ℕ) (h : Option Cherry) (t : ℝ) :
    conditionalTail n₀ m 0 (1 / 3) h t =
      (acceptedRows n₀ m h t : ℝ) / (3 : ℝ) ^ m := by
  sorry

theorem consistent_on_frequency_paths (n₀ : ℕ → ℕ) (n : ℕ → Counts)
    (p : SitePoint) (i : Cherry) (α : ℝ)
    (hp : inTriangle p) (hresolved : p.other < p.favored)
    (ha : 0 < α) (hb : α < 1)
    (hN : ∀ k : ℕ, n₀ k + total (n k) = k + 1)
    (hconst : Filter.Tendsto (fun k => (n₀ k : ℝ) / (k + 1))
      Filter.atTop (nhds p.const))
    (hcounts : ∀ j : Cherry, Filter.Tendsto (fun k => (n k j : ℝ) / (k + 1))
      Filter.atTop (nhds (siteProb p i j)))
    (hzero : ∀ j : Cherry, siteProb p i j = 0 → ∀ k, n k j = 0) :
    ∀ᶠ k in Filter.atTop, ∀ h : Option Cherry,
      (α < pValue (n₀ k) h (n k)) ↔ h = some i := by
  sorry

theorem published_fixture :
    pValue 762 none ![54, 41, 38] =
      (1677775519639228249550896835178699002659787322289670950265201 : ℝ) /
      11790184577738583171520872861412518665678211592275841109096961 ∧
    pValue 762 (some 0) ![54, 41, 38] = 1 ∧
    pValue 762 (some 1) ![54, 41, 38] =
      (28823891033183839730552124575257013206376104178500069298214188 : ℝ) /
      318334983598941745631063567258138003973311712991447709945617947 ∧
    pValue 762 (some 2) ![54, 41, 38] = pValue 762 (some 1) ![54, 41, 38] := by
  sorry

end YangExactTriplesChallenge
