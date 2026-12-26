import EvenFive.StatementSelections

namespace EvenFiveChallenge
open EvenFive

theorem potential_split (a b : ℕ) :
    P (a+b) = P a + P b + cross a b + G a b := by
  sorry

theorem energy_telescope (t : RTree) : energy t = penalties t := by
  sorry

theorem gap_gt_size (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : a≠b) (hs : 5≤a+b) :
    (a+b : ℚ)/63 < G a b := by
  sorry

theorem energy_lower (t : RTree) : -(leaves t : ℚ)/63≤energy t := by
  sorry

theorem global_five_bound (t : RTree) :
    q5 t ≤ P (leaves t) + (leaves t : ℚ)/63 := by
  sorry

theorem power_four_bound (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    0≤energy t ∧ (energy t=0 ↔ BalancedAboveFour t) := by
  sorry

theorem energy_equality_iff_three_extremal (t : RTree) :
    energy t=-(leaves t:ℚ)/63 ↔ ThreeExtremal t := by
  sorry

theorem five_global_with_equality (t : RTree) :
    q5 t≤P (leaves t)+(leaves t:ℚ)/63 ∧
    (q5 t=P (leaves t)+(leaves t:ℚ)/63 ↔ ThreeExtremal t) := by
  sorry

theorem finite_even_tree_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    q5 t≤q5 (fourTower h) ∧
    (q5 t=q5 (fourTower h) ↔ BalancedAboveFour t) := by
  sorry

theorem finite_even_tree_triple_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=3*2^h) :
    q5 t≤q5 (threeTower h) ∧
    (q5 t=q5 (threeTower h) ↔ ThreeExtremal t) := by
  sorry

theorem gap_product_identity (a b : ℕ) :
    (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 -
      (((a+b:ℕ):ℚ)^2-4) =
      ((a:ℚ)*(b:ℚ)-1)*(((a:ℚ)-(b:ℚ))^2-4) := by
  sorry

theorem gap_nonbalanced_beats_cubic (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hn : 7≤a+b)
    (himb : a+2≤b ∨ b+2≤a) :
    ((a+b:ℕ):ℚ)^3/108+((a+b:ℕ):ℚ)/63 < G a b := by
  sorry

theorem even_energy_cubic (e : RTree) (he : IsEven e) :
    energy e ≤ (leaves e:ℚ)^3/108 := by
  sorry

theorem finite_even_tree_five_all_host_sizes (e t : RTree)
    (he : IsEven e) (hn : leaves t=leaves e) :
    q5 t≤q5 e ∧ (q5 t=q5 e ↔ BalancedFromFive t) := by
  sorry

theorem optimal_of_ordered {k : ℕ} (hk : 4 ≤ k)
    (s : ∀ p, 1 ≤ p → p ≤ (k+1)/2 → OptimalSplit p)
    (hm : Ordered ((k+1)/2)) : OptimalSplit k := by
  sorry

theorem deletion_bound {K : ℕ} (S : Through K) (n : ℕ) :
    ∀ k, 1 ≤ k → k ≤ K → DeleteBound k n := by
  sorry

theorem doubling {K : ℕ} (S : Through K) (n : ℕ) :
    ∀ t k, t ≤ n → n ≤ t+1 → 1 ≤ k → k ≤ K → Twice k n t := by
  sorry

theorem split_maximum (k a b : ℕ) (hk : 1 ≤ k) :
    combine (profile a) (profile b) k ≤ f k (a+b) := by
  sorry

theorem through_all (K : ℕ) : Through K := by
  sorry

theorem ordered_of_through {K : ℕ} (S : Through K) : Ordered K := by
  sorry

theorem pattern_growth (k n : ℕ) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    rate k n ≤ load (k+1) n - load k n := by
  sorry

theorem copies_bound (t : RTree) (k : ℕ) (hk : 1 ≤ k) : copies t k ≤ f k (leaves t) := by
  sorry

theorem copies_even (e : RTree) (he : IsEven e) : copies e = profile (leaves e) := by
  sorry

theorem even_existence (n : ℕ) (hn : 1 ≤ n) : ∃ e : RTree, IsEven e ∧ leaves e = n := by
  sorry

theorem finite_even_all_patterns (k : ℕ) (e t : RTree) (hk : 1 ≤ k) (he : IsEven e)
    (hn : leaves t = leaves e) : copies t k ≤ copies e k := by
  sorry

theorem masks_all (t : RTree) (x : Mask t) : x ∈ masks t := by
  sorry

theorem selections_iff (t : RTree) (k : ℕ) (x : Mask t) :
    x ∈ selections t k ↔ chosen t x = k ∧ inducesEven t x := by
  sorry

theorem selections_count (t : RTree) (k : ℕ) (hk : 1 ≤ k) :
    ((selections t k).card : ℚ) = copies t k := by
  sorry

theorem finite_even_subsets (k : ℕ) (e t : RTree) (hk : 1 ≤ k) (he : IsEven e)
    (hn : leaves t = leaves e) : (selections t k).card ≤ (selections e k).card := by
  sorry

theorem five_specialization (t : RTree) :
    copies t 1 = (leaves t : ℚ) ∧ copies t 2 = c2 (leaves t) ∧
    copies t 3 = c3 (leaves t) ∧ copies t 5 = q5 t := by
  sorry

theorem five_optimal_subsets (e t : RTree) (he : IsEven e) (hn : leaves t = leaves e) :
    (selections t 5).card ≤ (selections e 5).card ∧
    ((selections t 5).card = (selections e 5).card ↔ BalancedFromFive t) := by
  sorry

end EvenFiveChallenge
