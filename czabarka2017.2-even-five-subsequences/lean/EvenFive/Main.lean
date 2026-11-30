import EvenFive.Extremizers

/-! Partial results for czabarka2017.2; no all-n all-k theorem is claimed. -/
namespace EvenFive

theorem finite_even_tree_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    q5 t≤q5 (fourTower h) ∧
    (q5 t=q5 (fourTower h) ↔ BalancedAboveFour t) := by
  have htower:=fourTower_leaves h
  have hz:=fourTower_energy h
  have hh:=five_maximum_power_of_two h t ht
  unfold energy at hz
  rw [htower] at hz
  have he : q5 (fourTower h)=P (4*2^h) := by linarith
  simpa [he] using hh

theorem finite_even_tree_triple_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=3*2^h) :
    q5 t≤q5 (threeTower h) ∧
    (q5 t=q5 (threeTower h) ↔ ThreeExtremal t) := by
  have htower:=threeTower_leaves h
  have hz:=threeTower_energy h
  have hh:=five_global_with_equality t
  unfold energy at hz
  rw [htower] at hz
  have he : q5 (threeTower h)=P (3*2^h)+(3*2^h:ℚ)/63 := by linarith
  rw [ht] at hh
  simpa only [he] using hh

end EvenFive
