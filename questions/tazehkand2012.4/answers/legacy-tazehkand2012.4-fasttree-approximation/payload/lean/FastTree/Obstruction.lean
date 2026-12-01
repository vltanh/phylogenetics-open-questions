import FastTree.Weights

namespace FastTree

open Finset
open scoped BigOperators

variable {n : ℕ} {r : Ranking (Taxon n)}

theorem anchor_time_of_main_reach
    (hs : Sorted (closeness (input n)) r) (i : Fin n) (y : Taxon n) (t : ℕ)
    (hy : main i ≠ y) (h : Reach r t (main i) y) :
    time r (anchor n) (main i) < t := by
  obtain ⟨u, hu⟩ := reach_first h hy
  by_cases ha : u = anchor n
  · subst u
    simpa [time_symm r (anchor n) (main i)] using hu.2
  · have hdom := incident_anchor_dominates i u hu.1.symm ha
    have htime := hs (anchor n) (main i) (main i) u
      (by simp [anchor, main]) hu.1 hdom
    exact lt_trans htime hu.2

/-- Every run rejects every bulk request, independently of all ties. -/
theorem bulk_rejected (hs : Sorted (closeness (input n)) r)
    (k i j : Fin n) (hki : k < i) (hij : i < j) :
    ¬Displays (output r) (main i) (main j) (main k) := by
  intro h
  obtain ⟨t, hij', hik'⟩ := (output_displays_iff r _ _ _).mp h
  have hne : main i ≠ main j := by simpa [main] using ne_of_lt hij
  have hai := anchor_time_of_main_reach hs i (main j) t.val hne hij'
  have hak := hs (anchor n) (main k) (anchor n) (main i)
    (by simp [anchor, main]) (by simp [anchor, main]) (earlier_anchor k i hki)
  have hia : Step r t.val (main i) (anchor n) :=
    ⟨by simp [main, anchor], by simpa [time_symm r (main i) (anchor n)] using hai⟩
  have hak' : Step r t.val (anchor n) (main k) :=
    ⟨by simp [anchor, main], lt_trans hak hai⟩
  exact hik' ((Relation.ReflTransGen.single hia).trans (.single hak'))

/-- In fact every anchor-main pair is grouped before every witness, including
pairs whose booster is absent from the input. -/
theorem booster_displayed (hs : Sorted (closeness (input n)) r)
    (i : Fin n) (d : Fin (2*n)) :
    Displays (output r) (anchor n) (main i) (witness d) := by
  have hne : anchor n ≠ main i := by simp [anchor, main]
  let t : Fin (Fintype.card (Edge (Taxon n))+1) :=
    ⟨time r (anchor n) (main i)+1, by have := time_lt r hne; omega⟩
  apply (output_displays_iff r _ _ _).mpr
  refine ⟨t, .single ⟨hne, Nat.lt_succ_self _⟩, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := reach_first (reach_symm h) (by simp [anchor, witness])
  have hlow := witness_weight_nonpos d u
  have hhigh := anchor_weight_high i
  have hn : (0 : ℤ) ≤ n := by positivity
  have htime := hs (anchor n) (main i) (witness d) u hne hu.1
    (by linarith)
  have := hu.2
  dsimp only [t] at this
  omega

theorem goodTree_isTree (n : ℕ) : IsTree (goodTree n) := levels_isTree goodLevel

theorem good_bulk (k i j : Fin n) (hki : k < i) (hij : i < j) :
    Displays (goodTree n) (main i) (main j) (main k) := by
  apply levels_displays goodLevel _ _ _ (n-1-i.val)
  · exact le_rfl
  · change n-1-j.val ≤ n-1-i.val
    omega
  · change n-1-i.val < n-1-k.val
    have := i.isLt
    omega

theorem good_booster (i : Fin n) (d : Fin (2*n)) :
    Displays (goodTree n) (anchor n) (main i) (witness d) := by
  apply levels_displays goodLevel _ _ _ n
  · exact le_rfl
  · change n-1-i.val ≤ n
    omega
  · change n < n+1+d.val
    omega

/-- Actual input compatibility, not a hypothesis about an assumed optimum. -/
theorem input_compatible (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    Displays (goodTree n) x y z := by
  rcases x with _ | (i | d) <;> rcases y with _ | (j | e) <;>
    rcases z with _ | (k | f) <;> simp only [input] at h
  all_goals first | contradiction | skip
  · exact good_booster j f
  · obtain ⟨C, hC, ha, hi, hf⟩ := good_booster i f
    exact ⟨C, hC, hi, ha, hf⟩
  · obtain ⟨hki, hkj, hij⟩ := h
    apply levels_displays goodLevel _ _ _ (max (n-1-i.val) (n-1-j.val))
    · exact le_max_left _ _
    · exact le_max_right _ _
    · change max (n-1-i.val) (n-1-j.val) < n-1-k.val
      have hi := i.isLt
      have hj := j.isLt
      apply max_lt <;> omega

end FastTree
