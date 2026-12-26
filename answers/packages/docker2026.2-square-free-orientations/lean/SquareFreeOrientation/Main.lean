import SquareFreeOrientation.Defs

set_option autoImplicit false

namespace SquareFreeOrientation

private theorem reachable_rank (A : Arcs) (rank : ℕ → ℕ)
    (h : ∀ e ∈ A, rank e.1 < rank e.2) {u v : ℕ} (path : reachable A u v) :
    rank u < rank v := by
  induction path with
  | single arc => exact h _ arc
  | tail _ arc ih => exact ih.trans (h _ arc)

private theorem acyclic_of_rank (A : Arcs) (rank : ℕ → ℕ)
    (h : ∀ e ∈ A, rank e.1 < rank e.2) : acyclic A :=
  fun v p => (Nat.lt_irrefl (rank v)) (reachable_rank A rank h p)

private theorem reachable_in_cut (A : Arcs) (C : Finset ℕ)
    (closed : ∀ a ∈ A, a.1 ∈ C → a.2 ∈ C) {u v : ℕ} (path : reachable A u v)
    (start : u ∈ C) : v ∈ C := by
  induction path with
  | single arc => exact closed _ arc start
  | tail _ arc ih => exact closed _ arc ih

private def reachCut (A : Arcs) (u n : ℕ) : Finset ℕ :=
  (List.range n).foldl
    (fun C _ => C ∪ (A.filter (fun e => e.1 ∈ C)).image Prod.snd) {u}

private def cutChecks (A : Arcs) (n : ℕ) : Prop :=
  ∀ e ∈ A, e.1 ∈ reachCut (A.erase e) e.1 n ∧
    e.2 ∉ reachCut (A.erase e) e.1 n ∧
    ∀ f ∈ A.erase e, f.1 ∈ reachCut (A.erase e) e.1 n →
      f.2 ∈ reachCut (A.erase e) e.1 n

private theorem safe_of_cuts (A : Arcs) (n : ℕ) (certificate : cutChecks A n)
    (exempt : Finset Edge) : ntExcept A exempt := by
  intro e he _ path
  obtain ⟨inside, outside, closed⟩ := certificate e he
  exact outside (reachable_in_cut _ _ closed path inside)

private def sources (G : Graph) (A : Arcs) : Finset ℕ :=
  (Finset.range G.n).filter fun v => ∀ e ∈ A, e.2 ≠ v

private def sinks (G : Graph) (A : Arcs) : Finset ℕ :=
  (Finset.range G.n).filter fun v => ∀ e ∈ A, e.1 ≠ v

private theorem source_mem (G : Graph) (A : Arcs) (v : ℕ) (hv : v < G.n) :
    v ∈ sources G A ↔ isSource A v := by
  simp only [sources, Finset.mem_filter, Finset.mem_range, hv, true_and, isSource]
  constructor
  · intro hv u arc
    exact hv (u,v) arc rfl
  · intro h e he eq
    exact h e.1 (eq ▸ he)

private theorem sink_mem (G : Graph) (A : Arcs) (v : ℕ) (hv : v < G.n) :
    v ∈ sinks G A ↔ isSink A v := by
  simp only [sinks, Finset.mem_filter, Finset.mem_range, hv, true_and, isSink]
  constructor
  · intro hv u arc
    exact hv (v,u) arc rfl
  · intro h e he eq
    exact h e.2 (eq ▸ he)

private theorem fork_orientation : orientation fork forkArcs.toFinset := by
  unfold orientation
  refine ⟨?_, ?_, ?_⟩
  · unfold Graph.valid
    decide
  · unfold Graph.adj
    decide
  · decide

private theorem fork_acyclic : acyclic forkArcs.toFinset := by
  apply acyclic_of_rank _ ([0,6,12,4,10,8,2,11,5,3,9,1,7].idxOf)
  decide

private theorem fork_source : sources fork forkArcs.toFinset = {0} := by decide
private theorem fork_sink : sinks fork forkArcs.toFinset = {1,7} := by decide

set_option maxRecDepth 60000 in
private theorem fork_cuts : cutChecks forkArcs.toFinset fork.n := by
  unfold cutChecks
  decide

/-- The displayed core orientation has central source, the two branch sinks,
and no transitive arcs, even on the edges to be replaced by wires. -/
theorem fork_witness :
    forkCandidate forkArcs.toFinset 0 ∧
    ntExcept forkArcs.toFinset ∅ ∧
    (∀ v < fork.n, isSink forkArcs.toFinset v ↔ v = 1 ∨ v = 7) := by
  have hsource (v : ℕ) (hv : v < fork.n) : isSource forkArcs.toFinset v ↔ v = 0 := by
    rw [← source_mem fork _ v hv, fork_source, Finset.mem_singleton]
  have hsink (v : ℕ) (hv : v < fork.n) : isSink forkArcs.toFinset v ↔ v = 1 ∨ v = 7 := by
    rw [← sink_mem fork _ v hv, fork_sink, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨⟨by decide, fork_orientation, fork_acyclic, safe_of_cuts _ _ fork_cuts _,
    hsource, ?_⟩, safe_of_cuts _ _ fork_cuts _, hsink⟩
  intro v hv h
  rcases (hsink v hv).mp h with rfl | rfl <;> decide

private theorem wire_orientation : orientation wire wireArcs.toFinset := by
  unfold orientation
  refine ⟨?_, ?_, ?_⟩
  · unfold Graph.valid
    decide
  · unfold Graph.adj
    decide
  · decide

private theorem wire_acyclic : acyclic wireArcs.toFinset := by
  apply acyclic_of_rank _ ([7,1,2,10,11,5,6,12,13,3,4,8,9,0].idxOf)
  decide

set_option maxRecDepth 60000 in
private theorem wire_cuts : cutChecks wireArcs.toFinset wire.n := by
  unfold cutChecks
  decide

/-- The Heawood graph with one edge removed has the displayed local
non-transitive orientation and two degree-two ports. -/
theorem wire_ntst_certificate :
    ntST wire entry exit wireArcs.toFinset ∧
    (wire.neighbors entry).card = 2 ∧ (wire.neighbors exit).card = 2 ∧
    (∀ v < wire.n, v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3) := by
  have sr : sources wire wireArcs.toFinset = {entry} := by decide
  have sk : sinks wire wireArcs.toFinset = {exit} := by decide
  have hdeg : ∀ v ∈ Finset.range wire.n,
      v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3 := by decide
  refine ⟨⟨by decide, by decide, by decide, wire_orientation, wire_acyclic,
    safe_of_cuts _ _ wire_cuts _, ?_, ?_⟩, by decide, by decide, ?_⟩
  · intro v hv
    rw [← source_mem wire _ v hv, sr, Finset.mem_singleton]
  · intro v hv
    rw [← sink_mem wire _ v hv, sk, Finset.mem_singleton]
  · exact fun v hv => hdeg v (Finset.mem_range.mpr hv)

private def linked : List Edge → ℕ → ℕ → Bool
  | [], u, v => u == v
  | e :: es, u, v => (e.1 == u) && linked es e.2 v

private theorem walk_reaches (A : Arcs) (start : Edge) (tail : List Edge) (v : ℕ)
    (connects : linked tail start.2 v = true)
    (arcs : ∀ e ∈ start :: tail, e ∈ A) : reachable A start.1 v := by
  induction tail generalizing start v with
  | nil =>
    have ends : start.2 = v := by simpa [linked] using connects
    rw [← ends]
    exact Relation.TransGen.single (arcs _ (List.mem_cons_self ..))
  | cons e tail ind =>
    have next : e.1 = start.2 ∧ linked tail e.2 v = true := by
      simpa [linked] using connects
    have path := ind e v next.2 (fun a ha => arcs a (List.mem_cons_of_mem _ ha))
    rw [next.1] at path
    exact path.head (arcs _ (List.mem_cons_self ..))

private theorem forbids_cycle (A : Arcs) (acyc : acyclic A) (start : Edge) (tail : List Edge)
    (connects : linked tail start.2 start.1 = true) :
    ¬ ∀ e ∈ start :: tail, e ∈ A :=
  fun hall => acyc _ (walk_reaches A start tail _ connects hall)

private theorem forbids_bypass (A : Arcs) (safe : ntExcept A stretched)
    (edge start : Edge) (tail : List Edge)
    (checked : unordered edge.1 edge.2 ∉ stretched)
    (starts : start.1 = edge.1) (connects : linked tail start.2 edge.2 = true)
    (avoids : ∀ e ∈ start :: tail, e ≠ edge) :
    ¬ ∀ e ∈ edge :: start :: tail, e ∈ A := by
  intro hall
  have path := walk_reaches (A.erase edge) start tail edge.2 connects
    (fun f hf => Finset.mem_erase.mpr ⟨avoids f hf, hall f (List.mem_cons_of_mem _ hf)⟩)
  rw [starts] at path
  exact safe edge (hall edge (List.mem_cons_self ..)) checked path

private theorem neighbors_of_arc (G : Graph) (A : Arcs) (orient : orientation G A)
    (u v : ℕ) (arc : (u,v) ∈ A) : u ∈ G.neighbors v ∧ v ∈ G.neighbors u := by
  have he := orient.2.1 (u,v) arc
  have hMax := (orient.1 _ he).2
  have fu := (le_max_left u v).trans_lt hMax
  have fv := (le_max_right u v).trans_lt hMax
  have eq : unordered v u = unordered u v := by simp [unordered, min_comm, max_comm]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr fu, he⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr fv, eq ▸ he⟩⟩

private theorem refuses_source (A : Arcs) (p v : ℕ) (c : forkCandidate A p)
    (hv : v < fork.n) (diff : v ≠ p) :
    ¬ ∀ w ∈ fork.neighbors v, (v,w) ∈ A := by
  intro outgoing
  apply diff ((c.2.2.2.2.1 v hv).mp ?_)
  intro w back
  have mem := (neighbors_of_arc fork A c.2.1 w v back).1
  have cycle : reachable A v v :=
    (Relation.TransGen.single (outgoing w mem)).tail back
  exact c.2.2.1 v cycle

private theorem refuses_sink (A : Arcs) (p v : ℕ) (c : forkCandidate A p)
    (hv : v < fork.n) (forbidden : ¬ (v ∈ ports ∧ v ≠ p)) :
    ¬ ∀ w ∈ fork.neighbors v, (w,v) ∈ A := by
  intro incoming
  apply forbidden (c.2.2.2.2.2 v hv ?_)
  intro w out
  have mem := (neighbors_of_arc fork A c.2.1 v w out).2
  have cycle : reachable A v v :=
    (Relation.TransGen.single out).tail (incoming w mem)
  exact c.2.2.1 v cycle

private theorem source_forbids_incoming (A : Arcs) (p u : ℕ) (c : forkCandidate A p)
    (hp : p < fork.n) : (u,p) ∉ A :=
  (c.2.2.2.2.1 p hp).mpr rfl u

private theorem no_arc_in_nil (A : Arcs) : (∀ e ∈ ([] : List Edge), e ∈ A) ↔ True := by
  simp

set_option maxHeartbeats 2000000 in
private theorem left_port_infeasible (A : Arcs) (c : forkCandidate A 1) : False := by
  have choose := c.2.1.2.2
  have edge_0_6 := choose (0,6) (by decide)
  have edge_0_12 := choose (0,12) (by decide)
  have edge_1_2 := choose (1,2) (by decide)
  have edge_1_3 := choose (1,3) (by decide)
  have edge_2_4 := choose (2,4) (by decide)
  have edge_2_8 := choose (2,8) (by decide)
  have edge_3_4 := choose (3,4) (by decide)
  have edge_3_5 := choose (3,5) (by decide)
  have edge_4_6 := choose (4,6) (by decide)
  have edge_5_6 := choose (5,6) (by decide)
  have edge_5_11 := choose (5,11) (by decide)
  have edge_7_8 := choose (7,8) (by decide)
  have edge_7_9 := choose (7,9) (by decide)
  have edge_8_10 := choose (8,10) (by decide)
  have edge_9_10 := choose (9,10) (by decide)
  have edge_9_11 := choose (9,11) (by decide)
  have edge_10_12 := choose (10,12) (by decide)
  have edge_11_12 := choose (11,12) (by decide)
  have check_1 := forbids_bypass A c.2.2.2.1 (12,0) (12,11) [(11,5), (5,6), (6,0)]
    (by decide) (by decide) (by decide) (by decide)
  have check_2 := forbids_bypass A c.2.2.2.1 (2,8) (2,4) [(4,6), (6,0), (0,12), (12,10), (10,8)]
    (by decide) (by decide) (by decide) (by decide)
  have check_3 := forbids_bypass A c.2.2.2.1 (10,12) (10,9) [(9,11), (11,12)]
    (by decide) (by decide) (by decide) (by decide)
  have check_4 := forbids_bypass A c.2.2.2.1 (8,10) (8,7) [(7,9), (9,10)]
    (by decide) (by decide) (by decide) (by decide)
  have check_5 := forbids_bypass A c.2.2.2.1 (11,9) (11,12) [(12,10), (10,9)]
    (by decide) (by decide) (by decide) (by decide)
  have check_6 := forbids_bypass A c.2.2.2.1 (9,7) (9,10) [(10,8), (8,7)]
    (by decide) (by decide) (by decide) (by decide)
  have check_7 := forbids_bypass A c.2.2.2.1 (11,12) (11,9) [(9,10), (10,12)]
    (by decide) (by decide) (by decide) (by decide)
  have check_8 := forbids_bypass A c.2.2.2.1 (8,7) (8,10) [(10,9), (9,7)]
    (by decide) (by decide) (by decide) (by decide)
  have check_9 := forbids_bypass A c.2.2.2.1 (1,2) (1,3) [(3,5), (5,11), (11,9), (9,7), (7,8), (8,2)]
    (by decide) (by decide) (by decide) (by decide)
  have check_10 := forbids_bypass A c.2.2.2.1 (1,2) (1,3) [(3,4), (4,2)]
    (by decide) (by decide) (by decide) (by decide)
  have check_11 := forbids_cycle A c.2.2.1 (12,10) [(10,9), (9,11), (11,12)] (by decide)
  have check_12 := forbids_cycle A c.2.2.1 (12,11) [(11,9), (9,10), (10,12)] (by decide)
  have check_13 := forbids_cycle A c.2.2.1 (10,8) [(8,7), (7,9), (9,10)] (by decide)
  have check_14 := forbids_cycle A c.2.2.1 (10,9) [(9,7), (7,8), (8,10)] (by decide)
  have check_15 := forbids_cycle A c.2.2.1 (6,4) [(4,3), (3,5), (5,6)] (by decide)
  have check_16 := forbids_cycle A c.2.2.1 (6,5) [(5,3), (3,4), (4,6)] (by decide)
  have check_17 := forbids_cycle A c.2.2.1 (12,11) [(11,5), (5,6), (6,0), (0,12)] (by decide)
  have check_18 := forbids_cycle A c.2.2.1 (12,10) [(10,8), (8,2), (2,4), (4,6), (6,0), (0,12)] (by decide)
  have check_19 := refuses_source A 1 12 c (by decide) (by decide)
  rw [show fork.neighbors 12 = {0,10,11} by decide] at check_19
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_19
  have check_20 := refuses_sink A 1 11 c (by decide) (by decide)
  rw [show fork.neighbors 11 = {5,9,12} by decide] at check_20
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_20
  have check_21 := refuses_source A 1 11 c (by decide) (by decide)
  rw [show fork.neighbors 11 = {5,9,12} by decide] at check_21
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_21
  have check_22 := refuses_sink A 1 10 c (by decide) (by decide)
  rw [show fork.neighbors 10 = {8,9,12} by decide] at check_22
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_22
  have check_23 := refuses_source A 1 10 c (by decide) (by decide)
  rw [show fork.neighbors 10 = {8,9,12} by decide] at check_23
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_23
  have check_24 := refuses_sink A 1 9 c (by decide) (by decide)
  rw [show fork.neighbors 9 = {7,10,11} by decide] at check_24
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_24
  have check_25 := refuses_source A 1 9 c (by decide) (by decide)
  rw [show fork.neighbors 9 = {7,10,11} by decide] at check_25
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_25
  have check_26 := refuses_sink A 1 8 c (by decide) (by decide)
  rw [show fork.neighbors 8 = {2,7,10} by decide] at check_26
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_26
  have check_27 := refuses_source A 1 7 c (by decide) (by decide)
  rw [show fork.neighbors 7 = {8,9} by decide] at check_27
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_27
  have check_28 := refuses_sink A 1 6 c (by decide) (by decide)
  rw [show fork.neighbors 6 = {0,4,5} by decide] at check_28
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_28
  have check_29 := refuses_source A 1 6 c (by decide) (by decide)
  rw [show fork.neighbors 6 = {0,4,5} by decide] at check_29
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_29
  have check_30 := refuses_sink A 1 5 c (by decide) (by decide)
  rw [show fork.neighbors 5 = {3,6,11} by decide] at check_30
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_30
  have check_31 := refuses_source A 1 5 c (by decide) (by decide)
  rw [show fork.neighbors 5 = {3,6,11} by decide] at check_31
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_31
  have check_32 := refuses_sink A 1 4 c (by decide) (by decide)
  rw [show fork.neighbors 4 = {2,3,6} by decide] at check_32
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_32
  have check_33 := refuses_source A 1 4 c (by decide) (by decide)
  rw [show fork.neighbors 4 = {2,3,6} by decide] at check_33
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_33
  have check_34 := refuses_sink A 1 3 c (by decide) (by decide)
  rw [show fork.neighbors 3 = {1,4,5} by decide] at check_34
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_34
  have check_35 := source_forbids_incoming A 1 3 c (by decide)
  have check_36 := source_forbids_incoming A 1 2 c (by decide)
  have check_37 := refuses_source A 1 0 c (by decide) (by decide)
  rw [show fork.neighbors 0 = {6,12} by decide] at check_37
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_37
  simp only [Prod.swap] at edge_0_6 edge_0_12 edge_1_2 edge_1_3 edge_2_4 edge_2_8 edge_3_4 edge_3_5 edge_4_6
  simp only [Prod.swap] at edge_5_6 edge_5_11 edge_7_8 edge_7_9 edge_8_10 edge_9_10 edge_9_11 edge_10_12 edge_11_12
  simp only [List.forall_mem_cons, no_arc_in_nil, and_true] at check_1 check_2 check_3 check_4 check_5 check_6 check_7 check_8 check_9
  simp only [List.forall_mem_cons, no_arc_in_nil, and_true] at check_10 check_11 check_12 check_13 check_14 check_15 check_16 check_17 check_18
  clear c choose
  grind (branches := 10000) only

set_option maxHeartbeats 2000000 in
private theorem right_port_infeasible (A : Arcs) (c : forkCandidate A 7) : False := by
  have choose := c.2.1.2.2
  have edge_0_6 := choose (0,6) (by decide)
  have edge_0_12 := choose (0,12) (by decide)
  have edge_1_2 := choose (1,2) (by decide)
  have edge_1_3 := choose (1,3) (by decide)
  have edge_2_4 := choose (2,4) (by decide)
  have edge_2_8 := choose (2,8) (by decide)
  have edge_3_4 := choose (3,4) (by decide)
  have edge_3_5 := choose (3,5) (by decide)
  have edge_4_6 := choose (4,6) (by decide)
  have edge_5_6 := choose (5,6) (by decide)
  have edge_5_11 := choose (5,11) (by decide)
  have edge_7_8 := choose (7,8) (by decide)
  have edge_7_9 := choose (7,9) (by decide)
  have edge_8_10 := choose (8,10) (by decide)
  have edge_9_10 := choose (9,10) (by decide)
  have edge_9_11 := choose (9,11) (by decide)
  have edge_10_12 := choose (10,12) (by decide)
  have edge_11_12 := choose (11,12) (by decide)
  have check_1 := forbids_bypass A c.2.2.2.1 (6,0) (6,5) [(5,11), (11,12), (12,0)]
    (by decide) (by decide) (by decide) (by decide)
  have check_2 := forbids_bypass A c.2.2.2.1 (8,2) (8,10) [(10,12), (12,0), (0,6), (6,4), (4,2)]
    (by decide) (by decide) (by decide) (by decide)
  have check_3 := forbids_bypass A c.2.2.2.1 (7,8) (7,9) [(9,11), (11,5), (5,3), (3,1), (1,2), (2,8)]
    (by decide) (by decide) (by decide) (by decide)
  have check_4 := forbids_bypass A c.2.2.2.1 (7,8) (7,9) [(9,10), (10,8)]
    (by decide) (by decide) (by decide) (by decide)
  have check_5 := forbids_bypass A c.2.2.2.1 (4,6) (4,3) [(3,5), (5,6)]
    (by decide) (by decide) (by decide) (by decide)
  have check_6 := forbids_bypass A c.2.2.2.1 (2,4) (2,1) [(1,3), (3,4)]
    (by decide) (by decide) (by decide) (by decide)
  have check_7 := forbids_bypass A c.2.2.2.1 (5,3) (5,6) [(6,4), (4,3)]
    (by decide) (by decide) (by decide) (by decide)
  have check_8 := forbids_bypass A c.2.2.2.1 (3,1) (3,4) [(4,2), (2,1)]
    (by decide) (by decide) (by decide) (by decide)
  have check_9 := forbids_bypass A c.2.2.2.1 (5,6) (5,3) [(3,4), (4,6)]
    (by decide) (by decide) (by decide) (by decide)
  have check_10 := forbids_bypass A c.2.2.2.1 (2,1) (2,4) [(4,3), (3,1)]
    (by decide) (by decide) (by decide) (by decide)
  have check_11 := forbids_cycle A c.2.2.1 (12,10) [(10,9), (9,11), (11,12)] (by decide)
  have check_12 := forbids_cycle A c.2.2.1 (12,11) [(11,9), (9,10), (10,12)] (by decide)
  have check_13 := forbids_cycle A c.2.2.1 (6,4) [(4,3), (3,5), (5,6)] (by decide)
  have check_14 := forbids_cycle A c.2.2.1 (6,5) [(5,3), (3,4), (4,6)] (by decide)
  have check_15 := forbids_cycle A c.2.2.1 (4,2) [(2,1), (1,3), (3,4)] (by decide)
  have check_16 := forbids_cycle A c.2.2.1 (4,3) [(3,1), (1,2), (2,4)] (by decide)
  have check_17 := forbids_cycle A c.2.2.1 (12,0) [(0,6), (6,5), (5,11), (11,12)] (by decide)
  have check_18 := forbids_cycle A c.2.2.1 (12,0) [(0,6), (6,4), (4,2), (2,8), (8,10), (10,12)] (by decide)
  have check_19 := refuses_sink A 7 12 c (by decide) (by decide)
  rw [show fork.neighbors 12 = {0,10,11} by decide] at check_19
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_19
  have check_20 := refuses_source A 7 12 c (by decide) (by decide)
  rw [show fork.neighbors 12 = {0,10,11} by decide] at check_20
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_20
  have check_21 := refuses_sink A 7 11 c (by decide) (by decide)
  rw [show fork.neighbors 11 = {5,9,12} by decide] at check_21
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_21
  have check_22 := refuses_source A 7 11 c (by decide) (by decide)
  rw [show fork.neighbors 11 = {5,9,12} by decide] at check_22
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_22
  have check_23 := refuses_sink A 7 10 c (by decide) (by decide)
  rw [show fork.neighbors 10 = {8,9,12} by decide] at check_23
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_23
  have check_24 := refuses_source A 7 10 c (by decide) (by decide)
  rw [show fork.neighbors 10 = {8,9,12} by decide] at check_24
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_24
  have check_25 := refuses_sink A 7 9 c (by decide) (by decide)
  rw [show fork.neighbors 9 = {7,10,11} by decide] at check_25
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_25
  have check_26 := source_forbids_incoming A 7 9 c (by decide)
  have check_27 := source_forbids_incoming A 7 8 c (by decide)
  have check_28 := refuses_source A 7 6 c (by decide) (by decide)
  rw [show fork.neighbors 6 = {0,4,5} by decide] at check_28
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_28
  have check_29 := refuses_sink A 7 5 c (by decide) (by decide)
  rw [show fork.neighbors 5 = {3,6,11} by decide] at check_29
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_29
  have check_30 := refuses_source A 7 5 c (by decide) (by decide)
  rw [show fork.neighbors 5 = {3,6,11} by decide] at check_30
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_30
  have check_31 := refuses_sink A 7 4 c (by decide) (by decide)
  rw [show fork.neighbors 4 = {2,3,6} by decide] at check_31
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_31
  have check_32 := refuses_source A 7 4 c (by decide) (by decide)
  rw [show fork.neighbors 4 = {2,3,6} by decide] at check_32
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_32
  have check_33 := refuses_sink A 7 3 c (by decide) (by decide)
  rw [show fork.neighbors 3 = {1,4,5} by decide] at check_33
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_33
  have check_34 := refuses_source A 7 3 c (by decide) (by decide)
  rw [show fork.neighbors 3 = {1,4,5} by decide] at check_34
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_34
  have check_35 := refuses_sink A 7 2 c (by decide) (by decide)
  rw [show fork.neighbors 2 = {1,4,8} by decide] at check_35
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_35
  have check_36 := refuses_source A 7 1 c (by decide) (by decide)
  rw [show fork.neighbors 1 = {2,3} by decide] at check_36
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_36
  have check_37 := refuses_source A 7 0 c (by decide) (by decide)
  rw [show fork.neighbors 0 = {6,12} by decide] at check_37
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at check_37
  simp only [Prod.swap] at edge_0_6 edge_0_12 edge_1_2 edge_1_3 edge_2_4 edge_2_8 edge_3_4 edge_3_5 edge_4_6
  simp only [Prod.swap] at edge_5_6 edge_5_11 edge_7_8 edge_7_9 edge_8_10 edge_9_10 edge_9_11 edge_10_12 edge_11_12
  simp only [List.forall_mem_cons, no_arc_in_nil, and_true] at check_1 check_2 check_3 check_4 check_5 check_6 check_7 check_8 check_9
  simp only [List.forall_mem_cons, no_arc_in_nil, and_true] at check_10 check_11 check_12 check_13 check_14 check_15 check_16 check_17 check_18
  clear c choose
  grind (branches := 10000) only

/-- The fork constraints with the stretched arcs exempted force central input. -/
theorem fork_forces_central_input (A : Arcs) (p : ℕ)
    (candidate : forkCandidate A p) : p = 0 := by
  have hp := candidate.1
  simp only [ports, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · exact False.elim (left_port_infeasible A candidate)
  · exact False.elim (right_port_infeasible A candidate)

private theorem wire_crosses (u v : ℕ) (arc : wire.adj u v) :
    (u < 7 ∧ 7 ≤ v) ∨ (v < 7 ∧ 7 ≤ u) := by
  have across : ∀ e ∈ wire.edges, e.1 < 7 ∧ 7 ≤ e.2 := by decide
  have h := across (unordered u v) arc
  rcases le_total u v with huv | hvu
  · exact Or.inl (by simpa [unordered, min_eq_left huv, max_eq_right huv] using h)
  · exact Or.inr (by simpa [unordered, min_eq_right hvu, max_eq_left hvu] using h)

private theorem wire_no_square (a b c d : ℕ)
    (ha : a < wire.n) (hb : b < wire.n) (hc : c < wire.n) (hd : d < wire.n)
    (ac : a ≠ c) (bd : b ≠ d) (hab : wire.adj a b) (hbc : wire.adj b c)
    (hcd : wire.adj c d) (hda : wire.adj d a) : False := by
  have counts : ∀ u ∈ Finset.range wire.n, ∀ v ∈ Finset.range wire.n, u ≠ v →
      (wire.neighbors u ∩ wire.neighbors v).card ≤ 1 := by decide
  have symm {u v : ℕ} (adj : wire.adj u v) : wire.adj v u := by
    simpa [Graph.adj, unordered, min_comm, max_comm] using adj
  have member {u v : ℕ} (bound : v < wire.n) (adj : wire.adj v u) :
      v ∈ wire.neighbors u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound, adj⟩
  have bMem : b ∈ wire.neighbors a ∩ wire.neighbors c :=
    Finset.mem_inter.mpr ⟨member hb (symm hab), member hb hbc⟩
  have dMem : d ∈ wire.neighbors a ∩ wire.neighbors c :=
    Finset.mem_inter.mpr ⟨member hd hda, member hd (symm hcd)⟩
  have hs : ({b,d} : Finset ℕ) ⊆ wire.neighbors a ∩ wire.neighbors c :=
    Finset.insert_subset_iff.mpr ⟨bMem, Finset.singleton_subset_iff.mpr dMem⟩
  have lower := Finset.card_le_card hs
  have upper := counts a (Finset.mem_range.mpr ha) c (Finset.mem_range.mpr hc) ac
  simp [bd] at lower
  omega

theorem wire_girth_six : wire.girthAtLeast 6 := by
  intro k hk cycle injective bounded edges
  by_contra! small
  interval_cases k
  · have e0 := wire_crosses (cycle 0) (cycle 1) (edges 0)
    have e1 := wire_crosses (cycle 1) (cycle 2) (edges 1)
    have e2 := wire_crosses (cycle 2) (cycle 0) (edges 2)
    omega
  · exact wire_no_square (cycle 0) (cycle 1) (cycle 2) (cycle 3)
      (bounded 0) (bounded 1) (bounded 2) (bounded 3)
      (fun h => (by decide : (0 : Fin 4) ≠ 2) (injective h))
      (fun h => (by decide : (1 : Fin 4) ≠ 3) (injective h))
      (edges 0) (edges 1) (edges 2) (edges 3)
  · have e0 := wire_crosses (cycle 0) (cycle 1) (edges 0)
    have e1 := wire_crosses (cycle 1) (cycle 2) (edges 1)
    have e2 := wire_crosses (cycle 2) (cycle 3) (edges 2)
    have e3 := wire_crosses (cycle 3) (cycle 4) (edges 3)
    have e4 := wire_crosses (cycle 4) (cycle 0) (edges 4)
    omega

/-- The explicit wire has girth at least six, the two specified degree-two
ports, and a non-transitive orientation between them. -/
theorem wire_certificate :
    ntST wire entry exit wireArcs.toFinset ∧ wire.girthAtLeast 6 ∧
    (wire.neighbors entry).card = 2 ∧ (wire.neighbors exit).card = 2 ∧
    (∀ v < wire.n, v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3) :=
  ⟨wire_ntst_certificate.1, wire_girth_six, wire_ntst_certificate.2⟩

private theorem internal_start (R : ℕ → ℕ → Prop) (W : Finset ℕ)
    (noCycle : ∀ v, ¬ Relation.TransGen R v v)
    (q : ℕ) (hq : q ∈ W) :
    ∃ p ∈ W, (p = q ∨ Relation.TransGen R p q) ∧ ∀ x ∈ W, ¬ R x p := by
  classical
  let prev (u v : ↥W) := Relation.TransGen R u.val v.val
  have : IsTrans ↥W prev := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have : Std.Irrefl prev := ⟨fun v => noCycle v.val⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl prev
  have forAll (z : ↥W) :
      ∃ p ∈ W, (p = z.val ∨ Relation.TransGen R p z.val) ∧ ∀ x ∈ W, ¬ R x p := by
    refine wf.induction (C := fun x => ∃ p ∈ W,
      (p = x.val ∨ Relation.TransGen R p x.val) ∧ ∀ u ∈ W, ¬ R u p) z ?_
    intro b smaller
    by_cases predecessor : ∃ x ∈ W, R x b.val
    · obtain ⟨x, hx, arc⟩ := predecessor
      obtain ⟨p, hp, same | path, source⟩ :=
        smaller ⟨x,hx⟩ (Relation.TransGen.single arc)
      · exact ⟨p, hp, Or.inr (Relation.TransGen.single (same.symm ▸ arc)), source⟩
      · exact ⟨p, hp, Or.inr (path.tail arc), source⟩
    · exact ⟨b.val, b.property, Or.inl rfl,
        fun x hx arc => predecessor ⟨x,hx,arc⟩⟩
  exact forAll ⟨q,hq⟩

private theorem wire_crossing_edge (G : Graph) (hG : G.valid) (u v x y : ℕ)
    (hu : u < G.n) (hv : v < G.n) (hx : x < G.n) (hy : G.n ≤ y)
    (adjacent : (G.addWire u v).adj x y) :
    (x = u ∧ y = G.n + entry) ∨ (x = v ∧ y = G.n + exit) := by
  change unordered x y ∈ G.edges ∪
    wire.edges.image (fun e => (G.n + e.1,G.n + e.2)) ∪
      {unordered u (G.n + entry),unordered (G.n + exit) v} at adjacent
  rw [show unordered x y = (x,y) by
    simp [unordered,min_eq_left (by omega : x ≤ y),max_eq_right (by omega : x ≤ y)]] at adjacent
  rcases Finset.mem_union.mp adjacent with inside | attached
  · rcases Finset.mem_union.mp inside with old | fresh
    · exact False.elim ((Nat.not_lt_of_ge hy) (hG _ old).2)
    · obtain ⟨e, _, equal⟩ := Finset.mem_image.mp fresh
      have same := congrArg Prod.fst equal
      omega
  · have left : unordered u (G.n + entry) = (u,G.n + entry) := by
      simp [unordered,min_eq_left (by omega : u ≤ G.n+entry),
        max_eq_right (by omega : u ≤ G.n+entry)]
    have right : unordered (G.n + exit) v = (v,G.n + exit) := by
      simp [unordered,min_eq_right (by omega : v ≤ G.n+exit),
        max_eq_left (by omega : v ≤ G.n+exit)]
    simpa only [left, right, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using attached

/-- Valid base labels leave precisely the two attachments crossing a wire. -/
theorem wire_cut (G : Graph) (hG : G.valid) (u v s t : ℕ) (hu : u < G.n) (hv : v < G.n)
    (hs : s < G.n) (ht : t < G.n) (A : Arcs)
    (cert : ntST (G.addWire u v) s t A) :
    ((u, G.n + entry) ∈ A ∧ (G.n + exit, v) ∈ A ∧ reachable A u v) ∨
    ((v, G.n + exit) ∈ A ∧ (G.n + entry, u) ∈ A ∧ reachable A v u) := by
  classical
  obtain ⟨_,_,_,ori,acyc,_,isGlobalSource,isGlobalSink⟩ := cert
  let W := Finset.Ico G.n (G.n + wire.n)
  let R : ℕ → ℕ → Prop := fun a b => (a,b) ∈ A
  have entryBound : entry < wire.n := by decide
  have exitBound : exit < wire.n := by decide
  have Wentry : G.n + entry ∈ W := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have Wexit : G.n + exit ∈ W := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have bound (x y : ℕ) (arc : (x,y) ∈ A) : x < G.n+wire.n ∧ y < G.n+wire.n := by
    have bounds := (ori.1 _ (ori.2.1 (x,y) arc)).2
    exact ⟨(le_max_left x y).trans_lt bounds, (le_max_right x y).trans_lt bounds⟩
  have enters (q : ℕ) (hq : q ∈ W) (noIn : ∀ x ∈ W, (x,q) ∉ A) :
      ((u,G.n+entry) ∈ A ∧ q = G.n+entry) ∨ ((v,G.n+exit) ∈ A ∧ q = G.n+exit) := by
    have qRange := Finset.mem_Ico.mp hq
    have qNotSource : ¬ isSource A q :=
      fun hh => (by omega : q ≠ s) ((isGlobalSource q qRange.2).mp hh)
    unfold isSource at qNotSource
    push Not at qNotSource
    obtain ⟨x, arc⟩ := qNotSource
    have xNot := fun hx : x ∈ W => noIn x hx arc
    have xLt : x < G.n := by
      by_contra! hn
      exact xNot (Finset.mem_Ico.mpr ⟨hn,(bound x q arc).1⟩)
    have cross := wire_crossing_edge G hG u v x q hu hv xLt qRange.1 (ori.2.1 (x,q) arc)
    rcases cross with ⟨hx, hq⟩ | ⟨hx,hq⟩
    · exact Or.inl ⟨(hx ▸ hq ▸ arc), hq⟩
    · exact Or.inr ⟨(hx ▸ hq ▸ arc), hq⟩
  have exits (q : ℕ) (hq : q ∈ W) (noOut : ∀ x ∈ W, (q,x) ∉ A) :
      ((G.n+entry,u) ∈ A) ∨ ((G.n+exit,v) ∈ A) := by
    have qRange := Finset.mem_Ico.mp hq
    have qNotSink : ¬ isSink A q :=
      fun hh => (by omega : q ≠ t) ((isGlobalSink q qRange.2).mp hh)
    unfold isSink at qNotSink
    push Not at qNotSink
    obtain ⟨x, arc⟩ := qNotSink
    have xNot := fun hx : x ∈ W => noOut x hx arc
    have xLt : x < G.n := by
      by_contra! hn
      exact xNot (Finset.mem_Ico.mpr ⟨hn,(bound q x arc).2⟩)
    have adj : (G.addWire u v).adj x q := by
      have forward := ori.2.1 (q,x) arc
      simpa [Graph.adj,unordered,min_comm,max_comm] using forward
    rcases wire_crossing_edge G hG u v x q hu hv xLt qRange.1 adj with ⟨hx,hq⟩ | ⟨hx,hq⟩
    · exact Or.inl (hx ▸ hq ▸ arc)
    · exact Or.inr (hx ▸ hq ▸ arc)
  have backwardsAcyclic (z : ℕ) : ¬ Relation.TransGen (Function.swap R) z z :=
    fun p => acyc z (Relation.transGen_swap.mp p)
  obtain ⟨z, hz, _, noOut⟩ := internal_start (Function.swap R) W backwardsAcyclic _ Wentry
  rcases exits z hz noOut with outLeft | outRight
  · obtain ⟨q, hq, path, noIn⟩ := internal_start R W acyc _ Wentry
    rcases enters q hq noIn with ⟨inLeft, _⟩ | ⟨inRight, same⟩
    · exact False.elim (acyc u ((Relation.TransGen.single inLeft).tail outLeft))
    · have dist : G.n + exit ≠ G.n + entry := by
        have : exit ≠ entry := by decide
        omega
      have path' := path.resolve_left (fun eq => dist (same.symm.trans eq))
      rw [same] at path'
      exact Or.inr ⟨inRight, outLeft, (path'.head inRight).tail outLeft⟩
  · obtain ⟨q, hq, path, noIn⟩ := internal_start R W acyc _ Wexit
    rcases enters q hq noIn with ⟨inLeft, same⟩ | ⟨inRight, _⟩
    · have dist : G.n + entry ≠ G.n + exit := by
        have : entry ≠ exit := by decide
        omega
      have path' := path.resolve_left (fun eq => dist (same.symm.trans eq))
      rw [same] at path'
      exact Or.inl ⟨inLeft, outRight, (path'.head inLeft).tail outRight⟩
    · exact False.elim (acyc v ((Relation.TransGen.single inRight).tail outRight))

end SquareFreeOrientation
