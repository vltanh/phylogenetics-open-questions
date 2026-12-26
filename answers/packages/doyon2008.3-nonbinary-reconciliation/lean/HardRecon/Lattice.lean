import HardRecon.Model

namespace HardRecon

theorem rankCompatible_min {a b c d : ℕ}
    (h : rankCompatible a b) (k : rankCompatible c d) :
    rankCompatible (min a c) (min b d) := by
  unfold rankCompatible at *
  simp only [min_def]
  split_ifs <;> omega

theorem rankCompatible_max {a b c d : ℕ}
    (h : rankCompatible a b) (k : rankCompatible c d) :
    rankCompatible (max a c) (max b d) := by
  unfold rankCompatible at *
  simp only [max_def]
  split_ifs <;> omega

theorem height_chooseMin {C : Type*} (height : C → ℕ) (a b : C) :
    height (chooseMin height a b) = min (height a) (height b) := by
  unfold chooseMin
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem height_chooseMax {C : Type*} (height : C → ℕ) (a b : C) :
    height (chooseMax height a b) = max (height a) (height b) := by
  unfold chooseMax
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

namespace Tree

theorem root_merge {C : Type*} (choose : C → C → C)
    (t : Tree) (a b : Assignment C t) :
    root t (merge choose t a b) = choose (root t a) (root t b) := by
  cases t <;> rfl

theorem rank_local_min {C : Type*} (height : C → ℕ) (allow : Tree → C → Prop)
    (t : Tree) (a b : Assignment C t)
    (ha : Local allow (fun x y => rankCompatible (height x) (height y)) t a)
    (hb : Local allow (fun x y => rankCompatible (height x) (height y)) t b) :
    Local allow (fun x y => rankCompatible (height x) (height y)) t
      (merge (chooseMin height) t a b) := by
  induction t with
  | leaf x =>
      change allow (.leaf x) (chooseMin height a b)
      unfold chooseMin
      split_ifs <;> assumption
  | node n f ih =>
      refine ⟨?_, fun i => ⟨?_, ih i (a.2 i) (b.2 i) (ha.2 i).2 (hb.2 i).2⟩⟩
      · change allow (.node n f) (chooseMin height a.1 b.1)
        unfold chooseMin
        split_ifs
        · exact ha.1
        · exact hb.1
      · simp only [merge, root_merge, height_chooseMin]
        exact rankCompatible_min (ha.2 i).1 (hb.2 i).1

theorem rank_local_max {C : Type*} (height : C → ℕ) (allow : Tree → C → Prop)
    (t : Tree) (a b : Assignment C t)
    (ha : Local allow (fun x y => rankCompatible (height x) (height y)) t a)
    (hb : Local allow (fun x y => rankCompatible (height x) (height y)) t b) :
    Local allow (fun x y => rankCompatible (height x) (height y)) t
      (merge (chooseMax height) t a b) := by
  induction t with
  | leaf x =>
      change allow (.leaf x) (chooseMax height a b)
      unfold chooseMax
      split_ifs <;> assumption
  | node n f ih =>
      refine ⟨?_, fun i => ⟨?_, ih i (a.2 i) (b.2 i) (ha.2 i).2 (hb.2 i).2⟩⟩
      · change allow (.node n f) (chooseMax height a.1 b.1)
        unfold chooseMax
        split_ifs
        · exact hb.1
        · exact ha.1
      · simp only [merge, root_merge, height_chooseMax]
        exact rankCompatible_max (ha.2 i).1 (hb.2 i).1

/-- Closure of actual hard-speciation cell mappings, not just a relaxed
inequality model. Every node keeps one of its two original allowed cells. -/
theorem hard_min_max_closed (s : SpeciesTree) {stem : Bool}
    (t : Tree) (a b : Assignment (s.State stem) t)
    (ha : Global (allowed s) (fun c d => compatible c.val d.val) t a)
    (hb : Global (allowed s) (fun c d => compatible c.val d.val) t b) :
    Global (allowed s) (fun c d => compatible c.val d.val) t
      (merge (chooseMin (fun c => c.val.rank)) t a b) ∧
    Global (allowed s) (fun c d => compatible c.val d.val) t
      (merge (chooseMax (fun c => c.val.rank)) t a b) := by
  have he : ∀ a : Assignment (s.State stem) t,
      Global (allowed s) (fun c d => compatible c.val d.val) t a ↔
      Local (allowed s) (fun c d => rankCompatible c.val.rank d.val.rank) t a := by
    intro a
    exact (global_iff_local (allow := allowed s)
      (rel := fun c d => compatible c.val d.val) (fun h k => compatible_trans h k) t a).trans
        (hard_local_iff_rank_local s t a)
  exact ⟨(he _).mpr (rank_local_min (fun c => c.val.rank) (allowed s) t a b
      ((he a).mp ha) ((he b).mp hb)),
    (he _).mpr (rank_local_max (fun c => c.val.rank) (allowed s) t a b
      ((he a).mp ha) ((he b).mp hb))⟩

end Tree

theorem feasible_min {V : Type*} (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b) :
    RankFeasible allow edge (fun v => min (a v) (b v)) := by
  constructor
  · intro v
    by_cases h : a v ≤ b v
    · simpa [min_eq_left h] using ha.1 v
    · simpa [min_eq_right (le_of_not_ge h)] using hb.1 v
  · intro u v h
    exact rankCompatible_min (ha.2 u v h) (hb.2 u v h)

theorem feasible_max {V : Type*} (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b) :
    RankFeasible allow edge (fun v => max (a v) (b v)) := by
  constructor
  · intro v
    by_cases h : a v ≤ b v
    · simpa [max_eq_right h] using hb.1 v
    · simpa [max_eq_left (le_of_not_ge h)] using ha.1 v
  · intro u v h
    exact rankCompatible_max (ha.2 u v h) (hb.2 u v h)

theorem median_feasible {V : Type*} (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b c : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b)
    (hc : RankFeasible allow edge c) :
    RankFeasible allow edge (fun v => median (a v) (b v) (c v)) := by
  exact feasible_max allow edge (feasible_min allow edge ha hb)
    (feasible_min allow edge (feasible_max allow edge ha hb) hc)

theorem scalar_median_optimal (a b c z : ℕ) :
    rankDistance a (median a b c) + rankDistance b (median a b c) +
      rankDistance c (median a b c) ≤
    rankDistance a z + rankDistance b z + rankDistance c z := by
  unfold median rankDistance
  omega

/-- The coordinate median is a feasible optimal three-sample consensus for
the explicit sum of species-cell rank distances. No NMC-distance equivalence
or optimality for PLR, event-set distance, or soft resolutions is asserted. -/
theorem median_consensus {V : Type*} [Fintype V]
    (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b c : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b)
    (hc : RankFeasible allow edge c) :
    RankFeasible allow edge (fun v => median (a v) (b v) (c v)) ∧
      ∀ z : V → ℕ,
        totalDistance a (fun v => median (a v) (b v) (c v)) +
        totalDistance b (fun v => median (a v) (b v) (c v)) +
        totalDistance c (fun v => median (a v) (b v) (c v)) ≤
        totalDistance a z + totalDistance b z + totalDistance c z := by
  refine ⟨median_feasible allow edge ha hb hc, ?_⟩
  intro z
  unfold totalDistance
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => scalar_median_optimal (a v) (b v) (c v) (z v)

end HardRecon
