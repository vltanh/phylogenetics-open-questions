import Sunflower.Main

namespace SunflowerChallenge
open Sunflower
open scoped BigOperators

theorem block_card (e m b : ℕ) :
    Fintype.card (BlockHistory e m b) = blockWays e m b := by
  exact Sunflower.block_card e m b

theorem a_above (m b : ℕ) (h : m < b) : a m b = 0 := by
  exact Sunflower.a_above m b h

theorem block_closed (e m b : ℕ) :
    blockWays e m b = e.descFactorial b * a m b := by
  exact Sunflower.block_closed e m b

theorem good_card (e : ℕ) (ms : List ℕ) :
    Fintype.card (GoodHistory e ms) = goodWays e ms := by
  exact Sunflower.good_card e ms

theorem falling_join (e b c : ℕ) :
    e.descFactorial b * (e - b).descFactorial c = e.descFactorial (b + c) := by
  exact Sunflower.falling_join e b c

theorem count_formula (e : ℕ) (ms : List ℕ) : goodWays e ms = closedCount e ms := by
  exact Sunflower.count_formula e ms

theorem used_le (ms : List ℕ) (bs : Occupancies ms) : used ms bs ≤ ms.sum := by
  exact Sunflower.used_le ms bs

theorem excessive_occupancy_zero (e : ℕ) (ms : List ℕ) (bs : Occupancies ms)
    (h : e < used ms bs) :
    e.descFactorial (used ms bs) * occupancyWeight ms bs = 0 := by
  exact Sunflower.excessive_occupancy_zero e ms bs h

theorem full_card (e n : ℕ) : Fintype.card (FullHistory e n) = totalWays e n := by
  exact Sunflower.full_card e n

theorem total_positive (e n : ℕ) (he : 0 < e) : 0 < totalWays e n := by
  exact Sunflower.total_positive e n he

theorem probability_formula (e : ℕ) (ms : List ℕ) :
    successProbability e ms = (closedCount e ms : ℚ) / (totalWays e ms.sum : ℚ) := by
  exact Sunflower.probability_formula e ms

theorem coefficient_convolution (m : ℕ) (ms : List ℕ) (b : ℕ) :
    coefficient (m :: ms) b =
      ∑ j : Fin (m + 1), if j.val ≤ b then a m j.val * coefficient ms (b - j.val) else 0 := by
  exact Sunflower.coefficient_convolution m ms b

theorem count_by_coefficients (e : ℕ) (ms : List ℕ) :
    closedCount e ms =
      ∑ b : Fin (ms.sum + 1), e.descFactorial b.val * coefficient ms b.val := by
  exact Sunflower.count_by_coefficients e ms

theorem zero_color (e : ℕ) (ms : List ℕ) : goodWays e (0 :: ms) = goodWays e ms := by
  exact Sunflower.zero_color e ms

theorem remove_zero_colors (e : ℕ) (ms : List ℕ) :
    goodWays e ms = goodWays e (removeZeros ms) := by
  exact Sunflower.remove_zero_colors e ms

theorem one_color_step (e : ℕ) (ms : List ℕ) :
    goodWays e (1 :: ms) = e * goodWays (e - 1) ms := by
  exact Sunflower.one_color_step e ms

theorem singleton_petals (e r : ℕ) : goodWays e (List.replicate r 1) = e.descFactorial r := by
  exact Sunflower.singleton_petals e r

theorem positive_weight_uses_slots (ms : List ℕ) (bs : Occupancies ms)
    (hp : ∀ m ∈ ms, 0 < m) (hw : 0 < occupancyWeight ms bs) :
    ms.length ≤ used ms bs := by
  exact Sunflower.positive_weight_uses_slots ms bs hp hw

theorem too_many_colors (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : e < ms.length) : goodWays e ms = 0 := by
  exact Sunflower.too_many_colors e ms hp h

theorem a_one_positive (m : ℕ) (hm : 0 < m) : 0 < a m 1 := by
  exact Sunflower.a_one_positive m hm

theorem good_positive (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : ms.length ≤ e) : 0 < goodWays e ms := by
  exact Sunflower.good_positive e ms hp h

theorem capacity_iff (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) : 0 < goodWays e ms ↔ ms.length ≤ e := by
  exact Sunflower.capacity_iff e ms hp

theorem merge_singles {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t t' : Obj) (colors : Finset Color)
    (hempty : obs t ∅ = obs t' ∅)
    (hpair : colors.Pairwise fun i j => Disjoint (support i) (support j))
    (hmerge : ∀ A B : Finset Color,
      Disjoint (UnionSupport support A) (UnionSupport support B) →
      obs t A = obs t' A → obs t B = obs t' B →
      obs t (A ∪ B) = obs t' (A ∪ B))
    (hsingle : SameSingles obs colors t t') : obs t colors = obs t' colors := by
  exact Sunflower.merge_singles support obs t t' colors hempty hpair hmerge hsingle

theorem overlap_prevents_uniqueness {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t : Obj) (colors : Finset Color)
    (restrict : ∀ t' A i, i ∈ A → obs t A = obs t' A → obs t {i} = obs t' {i})
    (ambiguous : ∀ i ∈ colors,
      ¬Disjoint (support i) (UnionSupport support (colors.erase i)) →
      ∃ t', t' ≠ t ∧ obs t {i} = obs t' {i} ∧
        obs t (colors.erase i) = obs t' (colors.erase i))
    (unique : ∀ t', SameSingles obs colors t t' → t' = t) :
    colors.Pairwise fun i j => Disjoint (support i) (support j) := by
  exact Sunflower.overlap_prevents_uniqueness support obs t colors restrict ambiguous unique

theorem observation_monotonicity {Obj Data : Type*} {I J : Type*}
    (small : Obj → I → Data) (large : Obj → J → Data) (t : Obj)
    (determines : ∀ t', (∀ j, large t j = large t' j) → ∀ i, small t i = small t' i)
    (unique : ∀ t', (∀ i, small t i = small t' i) → t' = t) :
    ∀ t', (∀ j, large t j = large t' j) → t' = t := by
  exact Sunflower.observation_monotonicity small large t determines unique

end SunflowerChallenge
