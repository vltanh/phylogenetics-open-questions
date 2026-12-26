import TailOneProposals.Defs

set_option autoImplicit false

open scoped BigOperators

namespace TailOneProposals

private theorem no_loop {N : Network} (hN : N.valid) (v : ℕ) : (v,v) ∉ N.arcs := by
  intro arc
  exact hN.2.1 v (.single arc)

private theorem pruning_incidents (N : Network) (hN : N.valid) (moving : Arc)
    (p c : ℕ) (h : Pruning N moving p c) :
    (∀ x, (x,moving.1) ∈ N.arcs ↔ x = p) ∧
    (∀ x, (moving.1,x) ∈ N.arcs ↔ x = c ∨ x = moving.2) := by
  have parentMap (x : ℕ) : x ∈ N.parents moving.1 ↔ (x,moving.1) ∈ N.arcs := by
    refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN.1 _ hx).1, hx⟩
  have childMap (x : ℕ) : x ∈ N.children moving.1 ↔ (moving.1,x) ∈ N.arcs := by
    refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN.1 _ hx).2, hx⟩
  have indegree : (N.parents moving.1).card = 1 := congrArg Prod.fst h.2.1
  have outdegree : (N.children moving.1).card = 2 := congrArg Prod.snd h.2.1
  have parents : ({p} : Finset _) = N.parents moving.1 := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr ((parentMap p).mpr h.2.2.1)
    · simp [indegree]
  have children : ({c,moving.2} : Finset _) = N.children moving.1 := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr
        ⟨(childMap c).mpr h.2.2.2.1, Finset.singleton_subset_iff.mpr ((childMap moving.2).mpr h.1)⟩
    · simp [outdegree, h.2.2.2.2]
  constructor
  · intro x
    rw [← parentMap x, ← parents]
    simp
  · intro x
    rw [← childMap x, ← children]
    simp

private theorem pruning_unique (N : Network) (hN : N.valid) (moving : Arc)
    (p c p' c' : ℕ) (h : Pruning N moving p c) (h' : Pruning N moving p' c') :
    p' = p ∧ c' = c := by
  obtain ⟨hparent, hchild⟩ := pruning_incidents N hN moving p c h
  exact ⟨(hparent p').mp h'.2.2.1,
    ((hchild c').mp h'.2.2.2.1).resolve_right h'.2.2.2.2⟩

private theorem fresh_neighbors (N : Network) (valid : N.valid) (moving target : Arc)
    (ht : target ∈ N.arcs) (w : ℕ) :
    IntermediateAdjacent N moving target w N.n ↔ Incident w target := by
  have endBound : (w,N.n) ∉ N.arcs := fun arc => (Nat.lt_irrefl _) (valid.1 _ arc).2
  have startBound : (N.n,w) ∉ N.arcs := fun arc => (Nat.lt_irrefl _) (valid.1 _ arc).1
  have ha := Nat.ne_of_lt (valid.1 _ ht).1
  have hb := Nat.ne_of_lt (valid.1 _ ht).2
  simp [IntermediateAdjacent, IntermediateArc, Incident, endBound, startBound,
    Ne.symm ha, Ne.symm hb, eq_comm]

/-- Distance one means sharing an endpoint with the old parent or remaining child. -/
theorem distance_one_endpoints (N : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (ht : target ∈ N.arcs)
    (he : target ≠ moving) (hp : target ≠ (p,moving.1)) (hc : target ≠ (moving.1,c)) :
    PublishedDistanceOne N moving target ↔ Incident p target ∨ Incident c target := by
  obtain ⟨parents, children⟩ := pruning_incidents N valid moving p c pruned
  have aDiff : target.1 ≠ moving.1 := by
    intro eq
    have same : target = (moving.1,target.2) := Prod.ext eq rfl
    have cases := (children target.2).mp (same ▸ ht)
    rcases cases with endEq | endEq
    · exact hc (Prod.ext eq endEq)
    · exact he (Prod.ext eq endEq)
  have bDiff : target.2 ≠ moving.1 := by
    intro eq
    have same : target = (target.1,moving.1) := Prod.ext rfl eq
    exact hp (Prod.ext ((parents target.1).mp (same ▸ ht)) eq)
  have notFresh : moving.1 ≠ N.n := Nat.ne_of_lt (valid.1 _ pruned.1).1
  have adj (w : ℕ) : IntermediateAdjacent N moving target moving.1 w ↔ w = p ∨ w = c := by
    simp only [IntermediateAdjacent, IntermediateArc, aDiff.symm, bDiff.symm, notFresh,
      false_and, and_false, or_false]
    constructor
    · rintro (⟨arc, kept, _⟩ | ⟨arc, _, _⟩)
      · exact Or.inr (((children w).mp arc).resolve_right fun hw => kept (Prod.ext rfl hw))
      · exact Or.inl ((parents w).mp arc)
    · intro h
      rcases h with hpw | hcw
      · subst w
        have neq : (p,moving.1) ≠ moving := by
          intro eq
          have pp : p = moving.1 := congrArg Prod.fst eq
          exact no_loop valid _ (pp ▸ pruned.2.2.1)
        exact Or.inr ⟨pruned.2.2.1, neq, hp.symm⟩
      · subst w
        exact Or.inl ⟨pruned.2.2.2.1,
          fun eq => pruned.2.2.2.2 (congrArg Prod.snd eq), hc.symm⟩
  unfold PublishedDistanceOne
  rw [fresh_neighbors N valid moving target ht]
  simp_rw [adj, fresh_neighbors N valid moving target ht]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, w, rfl | rfl, hw⟩
    · exact Or.inl hw
    · exact Or.inr hw
  · intro cases
    have hn : ¬ Incident moving.1 target := fun h =>
      h.elim aDiff bDiff
    cases cases with
    | inl h => exact ⟨hn, p, Or.inl rfl, h⟩
    | inr h => exact ⟨hn, c, Or.inr rfl, h⟩

/-- Summing a symmetric labelled kernel over two classes gives balanced mass. -/
theorem quotient_mass (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward : ℝ) (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward) :
    (U.card : ℝ) * forward = V.card * backward := by
  calc
    (U.card : ℝ) * forward = ∑ _ ∈ U, forward := by simp
    _ = ∑ x ∈ U, ∑ y ∈ V, Q x y := Finset.sum_congr rfl fun x hx => (rowU x hx).symm
    _ = ∑ y ∈ V, ∑ x ∈ U, Q x y := Finset.sum_comm
    _ = ∑ y ∈ V, ∑ x ∈ U, Q y x :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => symm x y
    _ = ∑ _ ∈ V, backward := Finset.sum_congr rfl rowV
    _ = V.card * backward := by simp

private theorem candidate_sides_disjoint (N : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (cand : Candidate N moving p c target) :
    ¬ (Incident p target ∧ Incident c target) := by
  have acyclic := valid.2.1
  have path : Relation.TransGen (fun x y => (x,y) ∈ N.arcs) p c :=
    (Relation.TransGen.single pruned.2.2.1).tail pruned.2.2.2.1
  have diff : p ≠ c := by
    intro eq
    exact acyclic p (eq.symm ▸ path)
  rintro ⟨hp | hp, hc | hc⟩
  · exact diff (hp.symm.trans hc)
  · exact cand.2.2.2.2.1 (Prod.ext hp hc)
  · have back : target = (c,p) := Prod.ext hc hp
    exact acyclic p (path.tail (back ▸ cand.1))
  · exact diff (hp.symm.trans hc)

private theorem slot_decodes_iff_raw {N : Network} {moving : Arc} {p c : ℕ}
    (S : Slots N moving p c) (target : Arc) (nonnull : target ≠ (p,c)) (slot : Fin 4) :
    S.decode slot = some (moving,target) ↔ S.raw slot = some target := by
  unfold Slots.decode
  cases hr : S.raw slot with
  | none => simp
  | some f =>
    by_cases null : f = (p,c)
    · simp [null, nonnull.symm]
    · simp [null]

/-- Each non-null valid descriptor has exactly one slot. -/
theorem slot_unique (N N' : Network) (valid : N.valid) (moving target : Arc)
    (p c : ℕ) (pruned : Pruning N moving p c) (S : Slots N moving p c)
    (good : TailOne N N' (moving,target)) :
    ∃! slot, S.decode slot = some (moving,target) := by
  obtain ⟨p', c', hp', cand, _⟩ := good
  obtain ⟨sameP, sameC⟩ := pruning_unique N valid moving p c p' c' pruned hp'
  subst p' c'
  have disjoint := candidate_sides_disjoint N valid moving target p c pruned cand
  obtain ⟨belongs, _, np, nc, nonnull, sides⟩ := cand
  simp only [slot_decodes_iff_raw S target nonnull]
  rcases sides with up | down
  · have chosen := (S.upMembership target).mpr ⟨belongs, up, np⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp chosen
    have ibound := (List.getElem?_eq_some_iff.mp hi).1
    have upBound := S.upBound
    refine ⟨⟨i, by omega⟩, ?_, ?_⟩
    · simpa [Slots.raw, show i < 2 by omega] using hi
    · intro code hcode
      unfold Slots.raw at hcode
      split at hcode
      · exact Fin.ext (S.upNoDup.eq_of_getElem?_eq ibound (hi.trans hcode.symm)).symm
      · have inDown := List.mem_iff_getElem?.mpr ⟨_, hcode⟩
        exact False.elim (disjoint ⟨up, (S.downMembership target).mp inDown |>.2.1⟩)
  · have chosen := (S.downMembership target).mpr ⟨belongs, down, nc⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp chosen
    have ibound := (List.getElem?_eq_some_iff.mp hi).1
    have downBound := S.downBound
    refine ⟨⟨i+2, by omega⟩, ?_, ?_⟩
    · simpa [Slots.raw, show ¬ i+2 < 2 by omega] using hi
    · intro code hcode
      unfold Slots.raw at hcode
      split at hcode
      · have inUp := List.mem_iff_getElem?.mpr ⟨_, hcode⟩
        exact False.elim (disjoint ⟨(S.upMembership target).mp inUp |>.2.1, down⟩)
      · have value := S.downNoDup.eq_of_getElem?_eq ibound (hi.trans hcode.symm)
        apply Fin.ext
        change code.val = i+2
        omega

private def incidentArcs (N : Network) (v : ℕ) : Finset Arc :=
  (N.parents v).image (fun w => (w,v)) ∪ (N.children v).image (fun w => (v,w))

private theorem incidentArcs_mem (N : Network) (valid : N.valid) (v : ℕ) (e : Arc) :
    e ∈ incidentArcs N v ↔ e ∈ N.arcs ∧ Incident v e := by
  classical
  rcases e with ⟨u,w⟩
  simp only [incidentArcs, Finset.mem_union, Finset.mem_image,
    Network.parents, Network.children, Finset.mem_filter, Finset.mem_range,
    Prod.mk.injEq, Incident]
  constructor
  · rintro (⟨x, ⟨_, arc⟩, rfl, rfl⟩ | ⟨x, ⟨_, arc⟩, rfl, rfl⟩)
    · exact ⟨arc, Or.inr rfl⟩
    · exact ⟨arc, Or.inl rfl⟩
  · rintro ⟨arc, rfl | rfl⟩
    · exact Or.inr ⟨_, ⟨(valid.1 _ arc).2, arc⟩, rfl, rfl⟩
    · exact Or.inl ⟨_, ⟨(valid.1 _ arc).1, arc⟩, rfl, rfl⟩

private theorem incidentArcs_card (N : Network) (valid : N.valid) (v : ℕ)
    (hv : v < N.n) : (incidentArcs N v).card ≤ 3 := by
  have incom : Function.Injective (fun w : ℕ => (w,v)) := fun _ _ h => congrArg Prod.fst h
  have out : Function.Injective (fun w : ℕ => (v,w)) := fun _ _ h => congrArg Prod.snd h
  have apart : Disjoint ((N.parents v).image fun w => (w,v))
      ((N.children v).image fun w => (v,w)) := by
    apply Finset.disjoint_left.mpr
    intro e he₁ he₂
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨b, hb, hbArc⟩ := Finset.mem_image.mp he₂
    have ae : a = v := (congrArg Prod.fst hbArc).symm
    subst a
    exact no_loop valid v (Finset.mem_filter.mp ha).2
  unfold incidentArcs
  rw [Finset.card_union_of_disjoint apart, Finset.card_image_of_injective _ incom,
    Finset.card_image_of_injective _ out]
  have choices := valid.2.2.2 v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at choices
  change (N.parents v).card + (N.children v).card ≤ 3
  rcases choices with z | z | z | z <;>
    have hin := congrArg Prod.fst z <;>
    have hout := congrArg Prod.snd z <;>
    simp only [Network.degrees] at hin hout <;> omega

private noncomputable def slots_of_pruning (N : Network) (valid : N.valid) (moving : Arc)
    (p c : ℕ) (h : Pruning N moving p c) : Slots N moving p c := by
  classical
  let up := (incidentArcs N p).erase (p,moving.1)
  let down := (incidentArcs N c).erase (moving.1,c)
  have hp := (valid.1 _ h.2.2.1).1
  have hc := (valid.1 _ h.2.2.2.1).2
  have inUp : (p,moving.1) ∈ incidentArcs N p :=
    (incidentArcs_mem N valid _ _).mpr ⟨h.2.2.1, Or.inl rfl⟩
  have inDown : (moving.1,c) ∈ incidentArcs N c :=
    (incidentArcs_mem N valid _ _).mpr ⟨h.2.2.2.1, Or.inr rfl⟩
  refine ⟨up.toList, down.toList, Finset.nodup_toList _, Finset.nodup_toList _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.length_toList, Finset.card_erase_of_mem inUp]
    have bound := incidentArcs_card N valid p hp
    omega
  · rw [Finset.length_toList, Finset.card_erase_of_mem inDown]
    have bound := incidentArcs_card N valid c hc
    omega
  · intro e
    simp [up, incidentArcs_mem N valid, and_comm, and_left_comm]
  · intro e
    simp [down, incidentArcs_mem N valid, and_comm, and_left_comm]

/-- Each side supplies a duplicate-free list of length at most two. -/
theorem slots_exist (N : Network) (valid : N.valid) (moving : Arc)
    (p c : ℕ) (h : Pruning N moving p c) : Nonempty (Slots N moving p c) :=
  ⟨slots_of_pruning N valid moving p c h⟩

/-- The unchanged moving arc and suppressed source arc give a valid inverse. -/
theorem reverse_valid (N N' : Network) (valid : N.valid)
    (moving target : Arc) (p c : ℕ) (pruned : Pruning N moving p c)
    (good : TailOne N N' (moving,target)) :
    TailOne N' N (moving,(p,c)) ∧ Pruning N' moving target.1 target.2 := by
  classical
  obtain ⟨p', c', hp', cand, _, apart, order, arcs, valid', different⟩ := good
  obtain ⟨sameP, sameC⟩ := pruning_unique N valid moving p c p' c' pruned hp'
  subst p' c'
  let old : Finset Arc := {(p,moving.1),(moving.1,c),target}
  let L := prunedArcs N moving p c target
  let R := insertedArcs moving p c target
  change Disjoint L R at apart
  change N'.arcs = L ∪ R at arcs
  have oldSub : old ⊆ N.arcs := by
    exact Finset.insert_subset_iff.mpr ⟨pruned.2.2.1, Finset.insert_subset_iff.mpr
      ⟨pruned.2.2.2.1, Finset.singleton_subset_iff.mpr cand.1⟩⟩
  have pDiff : p ≠ moving.1 := by
    intro eq
    exact no_loop valid _ (eq ▸ pruned.2.2.1)
  have cDiff : c ≠ moving.1 := by
    intro eq
    exact no_loop valid _ (eq ▸ pruned.2.2.2.1)
  have moveLeft : moving ∈ L := by
    have hfirst : moving ≠ (p,moving.1) := fun eq => pDiff (congrArg Prod.fst eq).symm
    have hsecond : moving ≠ (moving.1,c) := fun eq => pruned.2.2.2.2 (congrArg Prod.snd eq).symm
    simp [L, prunedArcs, pruned.1, hfirst, hsecond, cand.2.1.symm]
  have parentR : (target.1,moving.1) ∈ R := by simp [R, insertedArcs]
  have childR : (moving.1,target.2) ∈ R := by simp [R, insertedArcs]
  have skipR : (p,c) ∈ R := by simp [R, insertedArcs]
  have childDiff : target.2 ≠ moving.2 := by
    intro eq
    have member : moving ∈ R := by
      have same : (moving.1,target.2) = moving := Prod.ext rfl eq
      exact same ▸ childR
    exact Finset.disjoint_left.mp apart moveLeft member
  have newMoving : moving ∈ N'.arcs := arcs ▸ Finset.mem_union_left R moveLeft
  have newParent : (target.1,moving.1) ∈ N'.arcs := arcs ▸ Finset.mem_union_right L parentR
  have newChild : (moving.1,target.2) ∈ N'.arcs := arcs ▸ Finset.mem_union_right L childR
  have newSkip : (p,c) ∈ N'.arcs := arcs ▸ Finset.mem_union_right L skipR
  have twoChildren : ({target.2,moving.2} : Finset _) ⊆ N'.children moving.1 := by
    apply Finset.insert_subset_iff.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (valid'.1 _ newChild).2, newChild⟩
    · exact Finset.singleton_subset_iff.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (valid'.1 _ newMoving).2, newMoving⟩)
  have enough : 2 ≤ (N'.children moving.1).card := by
    simpa [childDiff] using Finset.card_le_card twoChildren
  have choices := valid'.2.2.2 moving.1 (valid'.1 _ newMoving).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at choices
  have hTree : N'.degrees moving.1 = (1,2) := by
    rcases choices with h | h | h | h
    · have degree := congrArg Prod.snd h
      unfold Network.degrees at degree
      omega
    · have degree := congrArg Prod.snd h
      unfold Network.degrees at degree
      omega
    · exact h
    · have degree := congrArg Prod.snd h
      unfold Network.degrees at degree
      omega
  have newPruning : Pruning N' moving target.1 target.2 :=
    ⟨newMoving, hTree, newParent, newChild, childDiff⟩
  have inverseInc : Incident target.1 (p,c) ∨ Incident target.2 (p,c) := by
    have inc := cand.2.2.2.2.2
    unfold Incident at *
    rcases inc with (hp | hp) | (hc | hc)
    · exact Or.inl (Or.inl hp.symm)
    · exact Or.inr (Or.inl hp.symm)
    · exact Or.inl (Or.inr hc.symm)
    · exact Or.inr (Or.inr hc.symm)
  have newCand : Candidate N' moving target.1 target.2 (p,c) :=
    ⟨newSkip, fun eq => pDiff (congrArg Prod.fst eq), fun eq => cDiff (congrArg Prod.snd eq),
      fun eq => pDiff (congrArg Prod.fst eq), cand.2.2.2.2.1.symm, inverseInc⟩
  have reverseR : insertedArcs moving target.1 target.2 (p,c) = old := by
    ext e
    simp [old, insertedArcs, or_comm, or_left_comm]
  have reverseL : prunedArcs N' moving target.1 target.2 (p,c) = L := by
    have removed : ({(target.1,moving.1),(moving.1,target.2),(p,c)} : Finset Arc) = R := by
      ext e
      simp only [R, insertedArcs, Finset.mem_insert, Finset.mem_singleton]
      tauto
    unfold prunedArcs
    rw [arcs, removed]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨mem, noR⟩ => mem.resolve_right noR,
      fun mem => ⟨Or.inl mem, fun hr => Finset.disjoint_left.mp apart mem hr⟩⟩
  have oldCard : old.card = 3 := by
    have neq : (p,moving.1) ≠ (moving.1,c) := fun e => pDiff (congrArg Prod.fst e)
    simp [old, neq, cand.2.2.1.symm, cand.2.2.2.1.symm]
  have oldDisjoint : Disjoint L old := Finset.disjoint_left.mpr fun e hmem hOld =>
    (Finset.mem_sdiff.mp hmem).2 hOld
  have restored : N.arcs = L ∪ old := (Finset.sdiff_union_of_subset oldSub).symm
  refine ⟨⟨target.1, target.2, newPruning, newCand, ?_⟩, newPruning⟩
  change (insertedArcs moving target.1 target.2 (p,c)).card = 3 ∧
    Disjoint (prunedArcs N' moving target.1 target.2 (p,c))
      (insertedArcs moving target.1 target.2 (p,c)) ∧
    N.n = N'.n ∧ N.arcs = prunedArcs N' moving target.1 target.2 (p,c) ∪
      insertedArcs moving target.1 target.2 (p,c) ∧ N.valid ∧ N'.arcs ≠ N.arcs
  rw [reverseR, reverseL]
  exact ⟨oldCard, oldDisjoint, order.symm, restored, valid, different.symm⟩

private theorem valid_from_topological_rank (N : Network) (root : ℕ) (rank : ℕ → ℕ)
    (bounded : ∀ e ∈ N.arcs, e.1 < N.n ∧ e.2 < N.n)
    (forward : ∀ e ∈ N.arcs, rank e.1 < rank e.2)
    (roots : ((Finset.range N.n).filter fun v => N.degrees v = (0,1)) = {root})
    (degrees : ∀ v ∈ Finset.range N.n,
      N.degrees v ∈ ({(0,1),(1,0),(1,2),(2,1)} : Finset (ℕ × ℕ))) :
    N.valid := by
  have hPath {u v : ℕ} (path : Relation.TransGen (fun a b => (a,b) ∈ N.arcs) u v) :
      rank u < rank v := by
    induction path with
    | single edge => exact forward _ edge
    | tail _ edge ih => exact ih.trans (forward _ edge)
  refine ⟨bounded, fun v path => (Nat.lt_irrefl (rank v)) (hPath path), ?_, ?_⟩
  · have mark (v : ℕ) : v < N.n ∧ N.degrees v = (0,1) ↔ v = root := by
      simpa only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] using
        Finset.ext_iff.mp roots v
    exact ⟨root, (mark root).mpr rfl, fun v hv => (mark v).mp hv⟩
  · exact fun v hv => degrees v (Finset.mem_range.mpr hv)

private theorem tree_valid : tree.valid := by
  apply valid_from_topological_rank tree 0 id <;> decide

private theorem rotated_tree_valid : rotatedTree.valid := by
  apply valid_from_topological_rank rotatedTree 0
    (fun v => if v = 1 then 2 else if v = 2 then 1 else v) <;> decide

/-- The labelled three-leaf rotation has two distinct Tail1 descriptors. -/
theorem three_leaf_collision :
    tree.valid ∧ rotatedTree.valid ∧
    TailOne tree rotatedTree ((2,5),(0,1)) ∧
    TailOne tree rotatedTree ((1,3),(2,4)) := by
  refine ⟨tree_valid, rotated_tree_valid, ?_, ?_⟩
  · refine ⟨1, 4, ?_, ?_, ?_, ?_, ?_, ?_, rotated_tree_valid, ?_⟩
    · unfold Pruning
      decide
    · unfold Candidate Incident
      decide
    all_goals decide
  · refine ⟨0, 2, ?_, ?_, ?_, ?_, ?_, ?_, rotated_tree_valid, ?_⟩
    · unfold Pruning
      decide
    · unfold Candidate Incident
      decide
    all_goals decide

theorem three_leaf_multiplicity_at_least_two :
    2 ≤ (descriptors tree rotatedTree).card := by
  classical
  have included : ({((2,5),(0,1)),((1,3),(2,4))} : Finset Descriptor) ⊆
      descriptors tree rotatedTree := by
    refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
    · exact Finset.mem_filter.mpr ⟨by decide, three_leaf_collision.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨by decide, three_leaf_collision.2.2.2⟩
  simpa using Finset.card_le_card included

/-- Given orbit-stabilizer cardinalities, the proposal ratio is the ratio of
the destination and source automorphism counts. -/
theorem quotient_ratio (X : Type) [DecidableEq X] (U V : Finset X)
    (Q : X → X → ℝ) (forward backward sourceAut destAut : ℝ)
    (symm : ∀ x y, Q x y = Q y x)
    (rowU : ∀ x ∈ U, ∑ y ∈ V, Q x y = forward)
    (rowV : ∀ y ∈ V, ∑ x ∈ U, Q y x = backward)
    (orbit : (U.card : ℝ) * sourceAut = V.card * destAut)
    (nonempty : V.Nonempty) (hasForward : forward ≠ 0) (hasAut : sourceAut ≠ 0) :
    backward / forward = destAut / sourceAut := by
  apply (div_eq_div_iff hasForward hasAut).mpr
  have count : (V.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr nonempty
  have balance := quotient_mass X U V Q forward backward symm rowU rowV
  apply mul_left_cancel₀ count
  calc
    (V.card : ℝ) * (backward * sourceAut) =
        ((V.card : ℝ) * backward) * sourceAut := by ring
    _ = ((U.card : ℝ) * forward) * sourceAut := by rw [← balance]
    _ = ((U.card : ℝ) * sourceAut) * forward := by ring
    _ = ((V.card : ℝ) * destAut) * forward := by rw [orbit]
    _ = (V.card : ℝ) * (destAut * forward) := by ring

/-- Searching the endpoints of removed arcs includes the moved tree vertex. -/
theorem moved_tail_incident_removed (N N' : Network) (valid : N.valid)
    (moving target : Arc) (good : TailOne N N' (moving,target)) :
    ∃ e ∈ N.arcs \ N'.arcs, Incident moving.1 e := by
  classical
  obtain ⟨p, c, pruned, cand, _, _, _, arcs, _, _⟩ := good
  have pArc := pruned.2.2.1
  have cArc := pruned.2.2.2.1
  have pDiff : p ≠ moving.1 := fun eq => no_loop valid _ (eq ▸ pArc)
  have cDiff : c ≠ moving.1 := fun eq => no_loop valid _ (eq ▸ cArc)
  by_cases parentKept : (p,moving.1) ∈ N'.arcs
  · by_cases childKept : (moving.1,c) ∈ N'.arcs
    · have excluded (e : Arc) (he : e ∈ ({(p,moving.1),(moving.1,c),target} : Finset Arc))
          (hkept : e ∈ N'.arcs) : e ∈ insertedArcs moving p c target := by
        rw [arcs] at hkept
        exact (Finset.mem_union.mp hkept).resolve_left
          (fun h => (Finset.mem_sdiff.mp h).2 he)
      have hparent := excluded (p,moving.1) (by simp) parentKept
      have hchild := excluded (moving.1,c) (by simp) childKept
      simp only [insertedArcs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hparent hchild
      rcases hparent with hp | hp | hp
      · exact False.elim (cDiff hp.2.symm)
      · rcases hchild with hc | hc | hc
        · exact False.elim (pDiff hc.1.symm)
        · exact False.elim (cDiff hc.2)
        · exact False.elim (cand.2.2.2.2.1 (Prod.ext hp.1.symm hc.2.symm))
      · exact False.elim (pDiff hp.1)
    · exact ⟨(moving.1,c), Finset.mem_sdiff.mpr ⟨cArc, childKept⟩, Or.inl rfl⟩
  · exact ⟨(p,moving.1), Finset.mem_sdiff.mpr ⟨pArc, parentKept⟩, Or.inr rfl⟩

end TailOneProposals
