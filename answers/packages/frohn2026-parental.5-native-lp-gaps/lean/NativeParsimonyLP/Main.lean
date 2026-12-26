module

public import NativeParsimonyLP.Defs

set_option autoImplicit false

@[expose] public section

namespace NativeParsimonyLP

private def zeroFraction (v s : ℕ) : ℚ :=
  if v ≤ 2 then 1 / 2 else if s = (if v = 4 ∨ v = 8 then 1 else 0) then 1 else 0

private def zeroPPS : PPS := ⟨zeroFraction, fun _ _ => 0, fun _ => 0⟩

private def zeroSPS : SPS :=
  ⟨zeroFraction, fun e => if e.2 = 3 ∨ e.2 = 4 then 1/2 else 1, fun _ => 0⟩

private def onePPS : PPS :=
  ⟨fun _ s => if s = 0 then 1 else 0, fun _ _ => 0, fun v => if v = 8 then 1 else 0⟩

private def oneSPS : SPS :=
  ⟨fun v s => if s = zeroLabel v then 1 else 0,
   fun e => if e.2 = 3 ∨ e.2 = 4 then if e.1 = 1 then 1 else 0 else 1,
   fun e => if e.2 = 8 then 1 else 0⟩


private theorem zero_nodes : zeroExample.nodes = {0,1,2,3,4,5,6,7,8} := by decide
private theorem zero_leaves : zeroExample.leaves = {6,7,8} := by decide
private theorem zero_internal : zeroExample.internal = {0,1,2,3,4,5} := by decide
private theorem zero_reticulations : zeroExample.reticulations = {3,4} := by decide
private theorem zero_root : zeroExample.root = 0 := rfl
private theorem zero_internal_other : zeroExample.internal.erase zeroExample.root = {1,2,3,4,5} := by decide

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
private theorem zeroPPS_feasible : zeroPPS.feasible zeroExample binaryStates zeroLabel false := by
  unfold PPS.feasible Unit Bit
  simp only [zero_internal, zero_root, zero_leaves]
  norm_num [zeroExample, zeroPPS, zeroFraction, PPS.mass, Network.parents, binaryStates,
    Finset.forall_mem_insert, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.image_insert, zeroLabel]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
private theorem zeroSPS_feasible : zeroSPS.feasible zeroExample binaryStates zeroLabel false := by
  unfold SPS.feasible Unit Bit
  simp only [zero_nodes, zero_leaves, zero_reticulations]
  norm_num [zeroExample, zeroSPS, zeroFraction, Network.parents, binaryStates, Finset.forall_mem_insert,
    Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.image_insert, zeroLabel]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
private theorem onePPS_feasible : onePPS.feasible zeroExample binaryStates zeroLabel true := by
  unfold PPS.feasible Unit Bit
  simp only [zero_internal, zero_root, zero_leaves]
  norm_num [zeroExample, onePPS, PPS.mass, Network.parents, binaryStates,
    Finset.forall_mem_insert, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.image_insert, zeroLabel]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
private theorem oneSPS_feasible : oneSPS.feasible zeroExample binaryStates zeroLabel true := by
  unfold SPS.feasible Unit Bit
  simp only [zero_nodes, zero_leaves, zero_reticulations]
  norm_num [zeroExample, oneSPS, Network.parents, binaryStates, Finset.forall_mem_insert,
    Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.image_insert, zeroLabel]

private theorem pps_nonneg {N : Network} {states : Finset ℕ} {label : ℕ → ℕ} {p : PPS} {mode : Bool}
    (h : p.feasible N states label mode)
    (leafIn : ∀ v ∈ N.leaves, ∃ u, (u, v) ∈ N.arcs) : 0 ≤ p.objective N states := by
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro v hv
    apply Finset.sum_nonneg
    intro s hs
    exact (h.2.2.2.1 v hv s hs).1.1
  · apply Finset.sum_nonneg
    intro v hv
    obtain ⟨u, e⟩ := leafIn v hv
    exact (h.2.2.2.2 (u, v) e hv).1.1

private theorem sps_nonneg {N : Network} {states : Finset ℕ} {label : ℕ → ℕ} {p : SPS} {mode : Bool}
    (h : p.feasible N states label mode) : 0 ≤ p.objective N := by
  exact Finset.sum_nonneg fun e he => (h.2.2.2.2.2 e he).2.1.1

/-- Both literal LPs have value zero at the same binary instance. -/
private theorem zero_lp_values :
    PPSValue zeroExample binaryStates zeroLabel false 0 ∧
    SPSValue zeroExample binaryStates zeroLabel false 0 := by
  constructor
  · refine ⟨⟨zeroPPS, zeroPPS_feasible, by simp [PPS.objective, zeroPPS]⟩, fun p h => pps_nonneg h ?_⟩
    intro v hv
    have hleaves : zeroExample.leaves = {6, 7, 8} := by decide
    rw [hleaves] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩
  · exact ⟨⟨zeroSPS, zeroSPS_feasible, by simp [SPS.objective, zeroSPS]⟩, fun _ h => sps_nonneg h⟩

/-- Both integral models admit a labelling of cost one at the same instance. -/
private theorem unit_ip_witnesses :
    (∃ p : PPS, p.feasible zeroExample binaryStates zeroLabel true ∧
      p.objective zeroExample binaryStates = 1) ∧
    (∃ p : SPS, p.feasible zeroExample binaryStates zeroLabel true ∧
      p.objective zeroExample = 1) :=
  ⟨⟨onePPS, onePPS_feasible, by norm_num [PPS.objective, onePPS, zero_leaves, Finset.sum_insert]⟩, ⟨oneSPS, oneSPS_feasible, by norm_num [SPS.objective, oneSPS, zeroExample, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton]⟩⟩

private theorem zero_leafIn : ∀ v ∈ zeroExample.leaves, ∃ u, (u, v) ∈ zeroExample.arcs := by
  intro v hv
  rw [zero_leaves] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩

private theorem pps_unit_lower (p : PPS) (h : p.feasible zeroExample binaryStates zeroLabel true) :
    1 ≤ p.objective zeroExample binaryStates := by
  by_contra! small
  have leaf_nonneg (v : ℕ) (hv : v ∈ zeroExample.leaves) : 0 ≤ p.leafChange v := by
    obtain ⟨u, he⟩ := zero_leafIn v hv
    exact (h.2.2.2.2 (u,v) he hv).1.1
  have row_nonneg (v s : ℕ) (hv : v ∈ zeroExample.internal.erase zeroExample.root)
      (hs : s ∈ binaryStates) : 0 ≤ p.change v s :=
    (h.2.2.2.1 v hv s hs).1.1
  have leaf_zero {u v : ℕ} (he : (u,v) ∈ zeroExample.arcs) (hv : v ∈ zeroExample.leaves) :
      p.leafChange v = 0 := by
    rcases (h.2.2.2.2 (u,v) he hv).2.1 rfl with hz | ho
    · exact hz
    · have ls := Finset.single_le_sum (fun z hz => leaf_nonneg z hz) hv
      have rs : (0 : ℚ) ≤ ∑ z ∈ zeroExample.internal.erase zeroExample.root,
          ∑ t ∈ binaryStates, p.change z t :=
        Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun t ht => row_nonneg z t hz ht
      unfold PPS.objective at small
      linarith
  have change_zero {v s : ℕ} (hv : v ∈ zeroExample.internal.erase zeroExample.root)
      (hs : s ∈ binaryStates) : p.change v s = 0 := by
    rcases (h.2.2.2.1 v hv s hs).2.1 rfl with hz | ho
    · exact hz
    · have rs := Finset.single_le_sum (fun t ht => row_nonneg v t hv ht) hs
      have ps := Finset.single_le_sum
        (fun z hz => Finset.sum_nonneg fun t ht => row_nonneg z t hz ht) hv
      have ls : (0 : ℚ) ≤ ∑ z ∈ zeroExample.leaves, p.leafChange z :=
        Finset.sum_nonneg fun z hz => leaf_nonneg z hz
      unfold PPS.objective at small
      linarith
  have forced_zero {v s : ℕ} (hv : v ∈ zeroExample.internal.erase zeroExample.root)
      (hs : s ∈ binaryStates) (parents_zero : ∀ u ∈ zeroExample.parents v, p.a u s = 0) :
      p.a v s = 0 := by
    have row := (h.2.2.2.1 v hv s hs).2.2
    rw [change_zero hv hs, Finset.sum_eq_zero parents_zero, sub_zero] at row
    exact le_antisymm row (h.1 v (Finset.mem_of_mem_erase hv) s hs).1.1
  have rbound : p.a 0 0 + p.a 0 1 ≤ 1 := by
    simpa [PPS.mass, binaryStates, Finset.sum_insert, zero_root] using h.2.2.1
  have root_missing : p.a 0 0 = 0 ∨ p.a 0 1 = 0 := by
    rcases (h.1 0 (by decide) 0 (by decide)).2 rfl with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm (by linarith) (h.1 0 (by decide) 1 (by decide)).1.1)
  have first_parents {s : ℕ} (hs : s ∈ binaryStates) (hz : p.a 0 s = 0) :
      p.a 1 s = 0 ∧ p.a 2 s = 0 := by
    constructor
    · apply forced_zero (by decide) hs
      intro u hu
      rw [show zeroExample.parents 1 = {0} by decide] at hu
      simpa using (Finset.mem_singleton.mp hu) ▸ hz
    · apply forced_zero (by decide) hs
      intro u hu
      rw [show zeroExample.parents 2 = {0} by decide] at hu
      simpa using (Finset.mem_singleton.mp hu) ▸ hz
  have retic_zero {v s : ℕ} (hv : v ∈ zeroExample.internal.erase zeroExample.root)
      (hparents : zeroExample.parents v = {1,2}) (hs : s ∈ binaryStates)
      (hz : p.a 0 s = 0) : p.a v s = 0 := by
    obtain ⟨h1,h2⟩ := first_parents hs hz
    apply forced_zero hv hs
    intro u hu
    rw [hparents] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h1
    · exact h2
  rcases root_missing with hz | hz
  · have h3 : p.a 3 0 = 0 := retic_zero (by decide) (by decide) (by decide) hz
    have h5 : p.a 5 0 = 0 := by
      apply forced_zero (by decide) (by decide)
      intro u hu
      rw [show zeroExample.parents 5 = {3} by decide] at hu
      simpa using (Finset.mem_singleton.mp hu) ▸ h3
    have hf := (h.2.2.2.2 (5,6) (by decide) (by decide)).2.2.2
    change 1 - p.a 5 0 ≤ p.leafChange 6 at hf
    rw [h5, leaf_zero (by decide : ((5,6) : Arc) ∈ zeroExample.arcs) (by decide)] at hf
    norm_num at hf
  · have h4 : p.a 4 1 = 0 := retic_zero (by decide) (by decide) (by decide) hz
    have hf := (h.2.2.2.2 (4,8) (by decide) (by decide)).2.2.2
    change 1 - p.a 4 1 ≤ p.leafChange 8 at hf
    rw [h4, leaf_zero (by decide : ((4,8) : Arc) ∈ zeroExample.arcs) (by decide)] at hf
    norm_num at hf

private theorem sps_unit_lower (p : SPS) (h : p.feasible zeroExample binaryStates zeroLabel true) :
    1 ≤ p.objective zeroExample := by
  by_contra! small
  have arc_zero {e : Arc} (he : e ∈ zeroExample.arcs) : p.change e = 0 := by
    rcases ((h.2.2.2.2.2 e he).2.2.1 rfl).2 with hz | ho
    · exact hz
    · have hs := Finset.single_le_sum (fun d hd => (h.2.2.2.2.2 d hd).2.1.1) he
      unfold SPS.objective at small
      linarith
  have chosen {e : Arc} (he : e ∈ zeroExample.arcs) (hs : p.select e = 1) :
      p.x e.1 1 = p.x e.2 1 := by
    have hr := (h.2.2.2.2.2 e he).2.2.2 1 (by decide)
    rw [arc_zero he, hs, sub_self, sub_zero] at hr
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hr (abs_nonneg _)))
  have on_tree {e : Arc} (he : e ∈ zeroExample.arcs) (hn : e.2 ∉ zeroExample.reticulations) :
      p.x e.1 1 = p.x e.2 1 :=
    chosen he (h.2.2.2.2.1 e he hn)
  have eq01 : p.x 0 1 = p.x 1 1 := on_tree (e := (0,1)) (by decide) (by decide)
  have eq02 : p.x 0 1 = p.x 2 1 := on_tree (e := (0,2)) (by decide) (by decide)
  have retic_match {v : ℕ} (hv : v ∈ zeroExample.reticulations)
      (hparents : zeroExample.parents v = {1,2}) (e1 : (1,v) ∈ zeroExample.arcs)
      (e2 : (2,v) ∈ zeroExample.arcs) : p.x 0 1 = p.x v 1 := by
    have switches := h.2.2.2.1 v hv
    rw [hparents] at switches
    simp [Finset.sum_insert] at switches
    rcases ((h.2.2.2.2.2 (1,v) e1).2.2.1 rfl).1 with h0 | h1
    · have h2 : p.select (2,v) = 1 := by linarith
      exact eq02.trans (chosen e2 h2)
    · exact eq01.trans (chosen e1 h1)
  have eq03 : p.x 0 1 = p.x 3 1 := retic_match (by decide) (by decide) (by decide) (by decide)
  have eq04 : p.x 0 1 = p.x 4 1 := retic_match (by decide) (by decide) (by decide) (by decide)
  have eq35 : p.x 3 1 = p.x 5 1 := on_tree (e := (3,5)) (by decide) (by decide)
  have eq56 : p.x 5 1 = p.x 6 1 := on_tree (e := (5,6)) (by decide) (by decide)
  have eq48 : p.x 4 1 = p.x 8 1 := on_tree (e := (4,8)) (by decide) (by decide)
  have leaf6 : p.x 6 0 = 1 := h.2.2.1 6 (by decide)
  have leaf8 : p.x 8 1 = 1 := h.2.2.1 8 (by decide)
  have total6 : p.x 6 0 + p.x 6 1 = 1 := by
    simpa [binaryStates, Finset.sum_insert] using h.1 6 (by decide)
  linarith

/-- Both literal integer programs have value one at the shared zero-LP instance. -/
private theorem unit_ip_values :
    PPSValue zeroExample binaryStates zeroLabel true 1 ∧
    SPSValue zeroExample binaryStates zeroLabel true 1 :=
  ⟨⟨unit_ip_witnesses.1, pps_unit_lower⟩, ⟨unit_ip_witnesses.2, sps_unit_lower⟩⟩

private theorem zeroExample_binary : zeroExample.Binary := by
  refine ⟨by decide, Or.inl (by decide), ?_, ?_⟩
  · have inc {u v : ℕ} (he : arcRel zeroExample.arcs u v) : u < v := by
      simp [arcRel, zeroExample, Finset.mem_insert, Prod.mk.injEq] at he
      grind
    intro v hloop
    have chain {u v : ℕ} (h : Relation.TransGen (arcRel zeroExample.arcs) u v) : u < v := by
      induction h with
      | single h => exact inc h
      | tail _ hlo hi => exact hi.trans (inc hlo)
    exact (Nat.lt_irrefl _) (chain hloop)
  · rw [zero_nodes, zero_root]
    norm_num [Finset.forall_mem_insert, Network.inDegree, Network.outDegree,
      Network.parents, Network.children, zeroExample, Finset.filter_insert, Finset.filter_singleton,
      Finset.image_insert]

/-- The shared instance has a positive integer score and zero relaxation for both native systems. -/
theorem unrestricted_zero_gap :
    zeroExample.Binary ∧ PPSValue zeroExample binaryStates zeroLabel false 0 ∧
    SPSValue zeroExample binaryStates zeroLabel false 0 ∧
    PPSValue zeroExample binaryStates zeroLabel true 1 ∧
    SPSValue zeroExample binaryStates zeroLabel true 1 :=
  ⟨zeroExample_binary, zero_lp_values.1, zero_lp_values.2, unit_ip_values.1, unit_ip_values.2⟩

/-- The PPS merge and leaf rows charge a deficit left by two bounded parent coordinates. -/
theorem pps_leaf_gadget_bound (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : PPS) (hp : p.feasible N S label false) (u v h leaf s : ℕ) (M : ℚ)
    (hdiff : u ≠ v) (hparents : N.parents h = {u, v})
    (hinternal : h ∈ N.internal.erase N.root) (hout : (h, leaf) ∈ N.arcs)
    (hleaf : leaf ∈ N.leaves) (hlabel : label leaf = s) (hs : s ∈ S)
    (hu : p.a u s ≤ M) (hv : p.a v s ≤ M) :
    max 0 (1 - 2 * M) ≤ p.change h s + p.leafChange leaf := by
  have atMerge := hp.2.2.2.1 h hinternal s hs
  have atLeaf := hp.2.2.2.2 (h,leaf) hout hleaf
  have lhs := atMerge.2.2
  have rhs := atLeaf.2.2.2
  rw [hparents, Finset.sum_insert (by simp [hdiff]), Finset.sum_singleton] at lhs
  rw [hlabel] at rhs
  apply max_le
  · exact add_nonneg atMerge.1.1 atLeaf.1.1
  · linarith

/-- The SPS merge and leaf rows charge at least half less the maximum parent coordinate. -/
theorem sps_leaf_gadget_bound (N : Network) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : SPS) (hp : p.feasible N S label false) (u v h leaf s : ℕ) (M : ℚ)
    (hdiff : u ≠ v) (hparents : N.parents h = {u, v})
    (hretic : h ∈ N.reticulations) (he : (u,h) ∈ N.arcs) (hf : (v,h) ∈ N.arcs)
    (hout : (h,leaf) ∈ N.arcs) (hleaf : leaf ∈ N.leaves) (htree : leaf ∉ N.reticulations)
    (hlabel : label leaf = s) (hs : s ∈ S) (hu : p.x u s ≤ M) (hv : p.x v s ≤ M) :
    1/2 - M ≤ p.change (u,h) + p.change (v,h) + p.change (h,leaf) := by
  have rowU := hp.2.2.2.2.2 (u,h) he
  have rowV := hp.2.2.2.2.2 (v,h) hf
  have rowLeaf := hp.2.2.2.2.2 (h,leaf) hout
  have selectors := hp.2.2.2.1 h hretic
  rw [hparents, Finset.sum_insert (by simp [hdiff]), Finset.sum_singleton] at selectors
  have pinned := hp.2.2.1 leaf hleaf
  rw [hlabel] at pinned
  have qU := rowU.2.2.2 s hs
  have qV := rowV.2.2.2 s hs
  have qLeaf := rowLeaf.2.2.2 s hs
  rw [hp.2.2.2.2.1 (h,leaf) hout htree, pinned] at qLeaf
  have uabs := neg_le_abs (p.x u s - p.x h s)
  have vabs := neg_le_abs (p.x v s - p.x h s)
  have labs := neg_le_abs (p.x h s - 1)
  linarith [rowU.2.1.1, rowV.2.1.1]

namespace OpenGoals

def AlternatingSpineExact : Prop :=
  ∀ (m : ℕ) (_ : 2 ≤ m),
    LevelOne (alternating m) ∧ (alternating m).TreeChild ∧
    (alternating m).HybridChildrenLeaves ∧ (alternating m).leaves.card = m+1 ∧
    PPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    SPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    PPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ) ∧
    SPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ)

def SpsGeneralLower : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (_ : ValidCharacter N S label) (p : SPS) (_ : p.feasible N S label false),
    (1/2 : ℚ) ≤ p.objective N

def SpsFrequencyRatio : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (_ : ValidCharacter N S label) (s : ℕ) (_ : MostFrequent N S label s)
    (ip lp : ℚ) (_ : SPSValue N S label true ip) (_ : SPSValue N S label false lp),
    ip ≤ 2 * ((N.leaves.card - Frequency N label s : ℕ) : ℚ) * lp

def SpsBinaryRatio : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (label : ℕ → ℕ)
    (_ : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (_ : SPSValue N binaryStates label true ip)
    (_ : SPSValue N binaryStates label false lp),
    ip ≤ 2 * ((N.leaves.card / 2 : ℕ) : ℚ) * lp

def NormalSpinesGap : Prop :=
  ∀ (k : ℕ) (_ : 1 ≤ k),
    (normalSpine k).Normal ∧ (normalSpine k).Temporal ∧
    (normalSpine k).HybridChildrenLeaves ∧
    PPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    SPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      PPSValue (normalSpine k) binaryStates (normalLabel k) true ip) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      SPSValue (normalSpine k) binaryStates (normalLabel k) true ip)

def LadderPpsExact : Prop :=
  ∀ (r : ℕ) (_ : 2 ≤ r) (diamond : Bool),
    LevelOne (ladder r diamond) ∧ (ladder r diamond).TreeChild ∧
    (ladder r diamond).reticulations.card = r ∧
    (diamond = true → (ladder r diamond).Normal ∧ (ladder r diamond).Temporal) ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) true 1 ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) false
      ((if diamond then 2 else 1) / (2 : ℚ)^r)

def PpsGeneralLower : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (_ : ValidCharacter N S label) (p : PPS) (_ : p.feasible N S label false),
    1 / (2 : ℚ)^N.reticulations.card ≤ p.objective N S

def PpsFrequencyRatio : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (_ : ValidCharacter N S label) (s : ℕ) (_ : MostFrequent N S label s)
    (ip lp : ℚ) (_ : PPSValue N S label true ip) (_ : PPSValue N S label false lp),
    ip ≤ ((N.leaves.card - Frequency N label s : ℕ) : ℚ) *
      (2 : ℚ)^N.reticulations.card * lp

def BinaryPpsReticulationRatio : Prop :=
  ∀ (N : Network) (_ : N.TreeChild) (label : ℕ → ℕ)
    (_ : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (_ : PPSValue N binaryStates label true ip)
    (_ : PPSValue N binaryStates label false lp),
    ip ≤ (1 + (N.reticulations.card : ℚ) * (2 : ℚ)^N.reticulations.card) * lp

end OpenGoals

end NativeParsimonyLP
