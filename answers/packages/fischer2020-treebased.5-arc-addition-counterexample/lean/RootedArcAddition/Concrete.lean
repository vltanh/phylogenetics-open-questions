import RootedArcAddition.TreeWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
An eleven-vertex binary counterexample to the upper inequality in
Fischer--Francis Conjecture 6.6. Finite graph certificates use kernel reduction.
-/

namespace RootedArcAddition.Counterexample

theorem graph_bounded (i : ℕ) (hi : i < 4) {u v : ℕ}
    (h : graph i u v) : u < 11+2*i ∧ v < 11+2*i := by
  have check : ∀ j : Fin 4, ∀ e ∈ edgeSet j.val,
      e.1 < 11+2*j.val ∧ e.2 < 11+2*j.val := by decide
  exact check ⟨i, hi⟩ (u, v) h

theorem graph_forward (i : ℕ) (hi : i < 4) {u v : ℕ}
    (h : graph i u v) : topRank u < topRank v := by
  have check : ∀ j : Fin 4, ∀ e ∈ edgeSet j.val,
      topRank e.1 < topRank e.2 := by decide
  exact check ⟨i, hi⟩ (u, v) h

theorem graph_acyclic (i : ℕ) (hi : i < 4) {u v : ℕ}
    (h : Reach (graph i) u v) (h' : Reach (graph i) v u) : u = v :=
  reach_antisymmetric_of_rank topRank (graph_forward i hi) h h'

theorem graph_loopless (i : ℕ) (hi : i < 4) (v : ℕ) : ¬graph i v v := by
  intro h
  exact (Nat.lt_irrefl _) (graph_forward i hi h)

theorem operation_bounded (E : ℕ → ℕ → Prop) (a b c d count : ℕ)
    (bounded : ∀ {u v}, E u v → u < count ∧ v < count)
    (source : E a b) (target : E c d) {u v : ℕ}
    (h : operation E a b c d count u v) : u < count+2 ∧ v < count+2 := by
  have hab := bounded source
  have hcd := bounded target
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h with ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with ⟨he, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := bounded he; omega
      · omega
      · omega
    · omega
    · omega
  · omega

def step (i : ℕ) (hi : i < 3) :
    RawStep (graph i) (graph (i+1)) (11+2*i) := by
  have source : graph i (sourceArc i).1 (sourceArc i).2 := by
    have check : ∀ j : Fin 3, graph j.val (sourceArc j.val).1
      (sourceArc j.val).2 := by decide
    exact check ⟨i, hi⟩
  have target : graph i (targetArc i).1 (targetArc i).2 := by
    have check : ∀ j : Fin 3, graph j.val (targetArc j.val).1
      (targetArc j.val).2 := by decide
    exact check ⟨i, hi⟩
  refine {
    sourceTail := (sourceArc i).1
    sourceHead := (sourceArc i).2
    targetTail := (targetArc i).1
    targetHead := (targetArc i).2
    source := source
    target := target
    different := ?_
    bounded := graph_bounded i (by omega)
    result := ?_
    loopless := by
      intro v h
      have := graph_forward (i+1) (by omega) h
      omega
    acyclic := graph_acyclic (i+1) (by omega) }
  · have check : ∀ j : Fin 3, sourceArc j.val ≠ targetArc j.val := by decide
    exact check ⟨i, hi⟩
  · intro u v
    change graph (i+1) u v ↔
      operation (graph i) (sourceArc i).1 (sourceArc i).2
        (targetArc i).1 (targetArc i).2 (11+2*i) u v
    have check : ∀ j : Fin 3, ∀ x y : Fin 17,
      graph (j.val+1) x.val y.val ↔
        operation (graph j.val) (sourceArc j.val).1 (sourceArc j.val).2
          (targetArc j.val).1 (targetArc j.val).2 (11+2*j.val) x.val y.val := by
      decide
    by_cases hu : u < 17
    · by_cases hv : v < 17
      · exact check ⟨i, hi⟩ ⟨u, hu⟩ ⟨v, hv⟩
      · constructor <;> intro h
        · have := graph_bounded (i+1) (by omega) h; omega
        · have := operation_bounded _ _ _ _ _ _
            (graph_bounded i (by omega)) source target h; omega
    · constructor <;> intro h
      · have := graph_bounded (i+1) (by omega) h; omega
      · have := operation_bounded _ _ _ _ _ _
          (graph_bounded i (by omega)) source target h; omega

theorem level_forward {u v : ℕ} (h : graph 0 u v) : level u < level v := by
  have check : ∀ e ∈ edgeSet 0, level e.1 < level e.2 := by decide
  exact check (u, v) h

theorem antichains_bounded : ∀ i, ∀ v ∈ antichains i, v < 11 := by decide

theorem antichains_size : ∀ i, 1 < (antichains i).card := by decide

theorem antichains_initial (i : Fin 3) :
    Antichain (Reach (graph 0)) (antichains i : Set ℕ) := by
  intro u hu v hv hne hp
  have same : ∀ j : Fin 3, ∀ x ∈ antichains j, ∀ y ∈ antichains j,
      level x = level y := by decide
  rcases reach_eq_or_rank_lt level level_forward hp with heq | hlt
  · exact hne heq
  · have := same i u hu v hv; omega

theorem two_edges {u w v : ℕ} (h : graph 0 u w) (h' : graph 0 w v) :
    Reach (graph 0) u v :=
  (Relation.ReflTransGen.single h).trans (Relation.ReflTransGen.single h')

theorem three_edges {u w x v : ℕ}
    (h : graph 0 u w) (h' : graph 0 w x) (h'' : graph 0 x v) :
    Reach (graph 0) u v :=
  (Relation.ReflTransGen.single h).trans
    ((Relation.ReflTransGen.single h').trans (Relation.ReflTransGen.single h''))

theorem antichains_ordered (i j : Fin 3) (hij : i < j) :
    Ordered (Reach (graph 0)) (antichains i : Set ℕ) (antichains j : Set ℕ) := by
  intro u hu v hv
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [antichains] at hu hv
  all_goals rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  all_goals first
    | exact .single (by decide)
    | exact two_edges (w := 3) (by decide) (by decide)
    | exact two_edges (w := 4) (by decide) (by decide)
    | exact three_edges (w := 3) (x := 5) (by decide) (by decide) (by decide)

/-- All three additions are necessary, against any legal augmentation,
including ones that subdivide previously inserted linking arcs. -/
theorem every_augmentation_needs_three (k : ℕ)
    (a : Augmentation (graph 0) 11 0 {10} k) : 3 ≤ k := by
  have initial (i : Fin 3) :
      Antichain (Reach (a.stage 0)) (antichains i : Set ℕ) := by
    rw [a.initial]
    exact antichains_initial i
  have ordered (i j : Fin 3) (hij : i < j) :
      Ordered (Reach (a.stage 0)) (antichains i : Set ℕ) (antichains j : Set ℕ) := by
    rw [a.initial]
    exact antichains_ordered i j hij
  let support : Support (a.stage k) (11+2*k) 1 :=
    a.support.toSupport (fun _ => 10) (by
      intro u hu
      have : u = 10 := Finset.mem_singleton.mp hu
      exact ⟨⟨0, by decide⟩, this⟩)
  exact raw_sequence_support_lower_bound (base := 11) (q := 3) (n := 1) (k := k)
    (by decide) antichains a.stage
    (fun i _ hv => antichains_bounded i _ hv) antichains_size initial ordered a.steps support

def finalSupport : Arborescence (graph 3) 17 0 {10} :=
  tableArborescence (graph 3) 17 0 {10} finalTree topRank
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def threeAdditions : Augmentation (graph 0) 11 0 {10} 3 where
  stage := graph
  initial := rfl
  steps := step
  support := finalSupport

theorem arc_distance_exactly_three : DistanceExactly (graph 0) 11 0 {10} 3 :=
  ⟨⟨threeAdditions⟩, every_augmentation_needs_three⟩

def surplusSupport : Arborescence (graph 0) 11 0 {8, 10} :=
  tableArborescence (graph 0) 11 0 {8, 10} surplusTree topRank
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem not_tree_based : ¬TreeBased (graph 0) 11 0 {10} := by
  intro ⟨T⟩
  let S : Support (graph 0) 11 1 :=
    T.toSupport (fun _ => 10) (by
      intro u hu
      exact ⟨⟨0, by decide⟩, Finset.mem_singleton.mp hu⟩)
  obtain ⟨leaf, hleaf⟩ := S.exists_leaf_assignment (by decide)
  let i : Fin 3 := ⟨0, by decide⟩
  have hle := antichain_card_le_leaf_count (antichains i) leaf
    (by
      intro u hu v hv heq
      exact hleaf u (antichains_bounded i u hu) v (antichains_bounded i v hv) heq)
    (antichains_initial i)
  have hgt := antichains_size i
  omega

theorem leaf_surplus_one : LeafSurplusOne (graph 0) 11 0 {10} := by
  refine ⟨⟨{8, 10}, ?_, ?_, ⟨surplusSupport⟩⟩, not_tree_based⟩ <;> decide

/-- This is a rooted binary network, with root 0 and unique labelled leaf 10.
The root-reachability assertion is supplied separately by `base_root_reaches`. -/
theorem binary_degrees :
    indegree 0 0 = 0 ∧ outdegree 0 0 = 2 ∧
    indegree 0 10 = 1 ∧ outdegree 0 10 = 0 ∧
    ∀ v : Fin 11, v.val ≠ 0 → v.val ≠ 10 →
      (indegree 0 v.val = 1 ∧ outdegree 0 v.val = 2) ∨
      (indegree 0 v.val = 2 ∧ outdegree 0 v.val = 1) := by decide

/-- Every intermediate table is also a binary network with the same root
and labelled leaf; acyclicity and root reachability are checked separately. -/
theorem all_stage_degrees : ∀ i : Fin 4,
    indegree i.val 0 = 0 ∧ outdegree i.val 0 = 2 ∧
    indegree i.val 10 = 1 ∧ outdegree i.val 10 = 0 ∧
    ∀ v : Fin (11+2*i.val), v.val ≠ 0 → v.val ≠ 10 →
      (indegree i.val v.val = 1 ∧ outdegree i.val v.val = 2) ∨
      (indegree i.val v.val = 2 ∧ outdegree i.val v.val = 1) := by decide

theorem base_root_reaches (v : ℕ) (hv : v < 11) : Reach (graph 0) 0 v :=
  reach_mono (fun {_ _} e => surplusSupport.subset e) (surplusSupport.root_reaches v hv)

theorem all_stage_root_reaches (i : ℕ) (hi : i < 4) (v : ℕ)
    (hv : v < 11+2*i) : Reach (graph i) 0 v := by
  have parents : ∀ j : Fin 4, ∀ x ∈ Finset.range (11+2*j.val), x ≠ 0 →
      ∃ y ∈ Finset.range (11+2*j.val), graph j.val y x := by decide
  have aux : ∀ r, ∀ x < 11+2*i, topRank x = r → Reach (graph i) 0 x := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro x hx hr
      by_cases hzero : x = 0
      · subst x; exact .refl
      · obtain ⟨y, hy, hyx⟩ := parents ⟨i, hi⟩ x (Finset.mem_range.mpr hx) hzero
        have hyr : topRank y < r := hr ▸ graph_forward i hi hyx
        exact (ih (topRank y) hyr y (Finset.mem_range.mp hy) rfl).tail hyx
  exact aux (topRank v) v hv rfl

/-- The exact eleven-vertex counterexample, with graph-level definitions of
leaf surplus and the minimum over all legal augmentation sequences. -/
theorem fischer_francis_counterexample :
    LeafSurplusOne (graph 0) 11 0 {10} ∧
    DistanceExactly (graph 0) 11 0 {10} 3 :=
  ⟨leaf_surplus_one, arc_distance_exactly_three⟩

end RootedArcAddition.Counterexample
