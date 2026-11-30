import EvenFive.Main

namespace EvenFiveChallenge
open EvenFive

theorem potential_split (a b : ℕ) :
    P (a+b) = P a + P b + cross a b + G a b:= by
  exact EvenFive.potential_split a b

theorem energy_telescope (t : RTree) : energy t = penalties t:= by
  exact EvenFive.energy_telescope t

theorem gap_gt_size (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : a≠b) (hs : 5≤a+b) :
    (a+b : ℚ)/63 < G a b:= by
  exact EvenFive.gap_gt_size a b ha hb hab hs

theorem energy_lower (t : RTree) : -(leaves t : ℚ)/63≤energy t:= by
  exact EvenFive.energy_lower t

theorem global_five_bound (t : RTree) :
    q5 t ≤ P (leaves t) + (leaves t : ℚ)/63:= by
  exact EvenFive.global_five_bound t

theorem power_four_bound (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    0≤energy t ∧ (energy t=0 ↔ BalancedAboveFour t):= by
  exact EvenFive.power_four_bound h t ht

theorem energy_equality_iff_three_extremal (t : RTree) :
    energy t=-(leaves t:ℚ)/63 ↔ ThreeExtremal t:= by
  exact EvenFive.energy_equality_iff_three_extremal t

theorem five_global_with_equality (t : RTree) :
    q5 t≤P (leaves t)+(leaves t:ℚ)/63 ∧
    (q5 t=P (leaves t)+(leaves t:ℚ)/63 ↔ ThreeExtremal t):= by
  exact EvenFive.five_global_with_equality t

theorem finite_even_tree_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    q5 t≤q5 (fourTower h) ∧
    (q5 t=q5 (fourTower h) ↔ BalancedAboveFour t):= by
  exact EvenFive.finite_even_tree_power_two h t ht

theorem finite_even_tree_triple_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=3*2^h) :
    q5 t≤q5 (threeTower h) ∧
    (q5 t=q5 (threeTower h) ↔ ThreeExtremal t):= by
  exact EvenFive.finite_even_tree_triple_power_two h t ht

theorem gap_product_identity (a b : ℕ) :
    (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 -
      (((a+b:ℕ):ℚ)^2-4) =
      ((a:ℚ)*(b:ℚ)-1)*(((a:ℚ)-(b:ℚ))^2-4):= by
  exact EvenFive.gap_product_identity a b

theorem gap_nonbalanced_beats_cubic (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hn : 7≤a+b)
    (himb : a+2≤b ∨ b+2≤a) :
    ((a+b:ℕ):ℚ)^3/108+((a+b:ℕ):ℚ)/63 < G a b:= by
  exact EvenFive.gap_nonbalanced_beats_cubic a b ha hb hn himb

theorem even_energy_cubic (e : RTree) (he : IsEven e) :
    energy e ≤ (leaves e:ℚ)^3/108:= by
  exact EvenFive.even_energy_cubic e he

theorem finite_even_tree_five_all_host_sizes (e t : RTree)
    (he : IsEven e) (hn : leaves t=leaves e) :
    q5 t≤q5 e ∧ (q5 t=q5 e ↔ BalancedFromFive t):= by
  exact EvenFive.finite_even_tree_five_all_host_sizes e t he hn

end EvenFiveChallenge
