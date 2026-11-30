import EvenFive.AllSizes

/-! Question czabarka2017.2: a partial solution of the finite even-tree
inducibility conjecture at two infinite host-size subsequences, for k=5.
All statements involve actual primitive recursive tree pattern counts;
no optimality assumption is included in the hypotheses. -/
namespace EvenFive

/-- At every size 4*2^h, every tree has no more E5 copies than the even host.
Moreover the exact unlabelled equality class is specified locally. -/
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

/-- On n=3*2^h, the global envelope is attained by a canonical even host.
Equality is characterized by complete equal splits to three-leaf bases. -/
theorem finite_even_tree_triple_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=3*2^h) :
    q5 t≤q5 (threeTower h) ∧
    (q5 t=q5 (threeTower h) ↔ ThreeExtremal t) := by
  have htower:=threeTower_leaves h
  have hz:=threeTower_energy h
  have hh:=five_global_with_equality t
  unfold energy at hz
  rw [htower] at hz
  have he : q5 (threeTower h)=P (3*2^h)+((3*2^h : ℕ) : ℚ)/63 := by linarith
  rw [ht] at hh
  simpa only [he] using hh

/-- The complete k=5 finite even-tree optimality theorem, with equality
characterization, at every host size. The all-k conjecture is still open. -/
theorem finite_even_tree_five_all_host_sizes (e t : RTree)
    (he : IsEven e) (hn : leaves t=leaves e) :
    q5 t≤q5 e ∧ (q5 t=q5 e ↔ BalancedFromFive t) := by
  exact finite_even_five_all_sizes e he t hn

end EvenFive
