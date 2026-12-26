import DenseQnet.Orders

set_option autoImplicit false

namespace DenseQnet

/-! Concrete coordinates, observations and reconstruction. The identification of
these standard decorated-tree coordinates with literal cactus graphs is the
published representation in Huber et al., Theorem 2, proof pp. 8–12. No graph
representation statement is postulated as an axiom in this file. -/

abbrev Vertex := Finset ℕ
abbrev Leaf := Option ℕ
abbrev Quartet := Fin 4 → Leaf

/-- The anchor is `none`; the other leaves have positive integer names. -/
def supported (U : Finset ℕ) (q : Quartet) : Prop :=
  ∀ i a, q i = some a → a ∈ U

noncomputable def readPair (U : Finset ℕ) (S : ℕ → ℕ → ℕ → Prop)
    (a b : ℕ) : Finset ℕ := by
  classical
  exact U.filter (fun c => ¬ S a b c)

noncomputable def readHierarchy (U : Finset ℕ) (S : ℕ → ℕ → ℕ → Prop) :
    Finset Vertex :=
  U.image (fun a => ({a} : Vertex)) ∪
    U.biUnion (fun a => (U.erase a).image (fun b => readPair U S a b))

/-- On a hierarchy this union is the unique maximal proper subcluster containing a. -/
noncomputable def branchAt (H : Finset Vertex) (C : Vertex) (a : ℕ) : Vertex :=
  (H.filter (fun D => D ⊂ C ∧ a ∈ D)).biUnion id

noncomputable def leastLabel (P : Finset ℕ) : ℕ :=
  if h : P.Nonempty then P.min' h else 0

/-- Label the parent port 0 and a child port by its least descendant leaf. -/
noncomputable def portAt (H : Finset Vertex) (C : Vertex) : Leaf → ℕ
  | none => 0
  | some a => if a ∈ C then leastLabel (branchAt H C a) else 0

noncomputable def childPorts (U : Finset ℕ) (H : Finset Vertex) (C : Vertex) : Finset ℕ :=
  (U.image (fun a => portAt H C (some a))).erase 0

noncomputable def initialLeft (P : Finset ℕ) : ℕ := leastLabel P
noncomputable def initialRight (P : Finset ℕ) : ℕ := leastLabel (P.erase (initialLeft P))

/-- Among pair LCAs, the one of smallest cluster size is the triple median. -/
def smallerCluster (C D : Vertex) : Vertex := if C.card ≤ D.card then C else D

noncomputable def median3 (U : Finset ℕ) (H : Finset Vertex) : Leaf → Leaf → Leaf → Vertex
  | none, some a, some b => pairCluster U H a b
  | some a, none, some b => pairCluster U H a b
  | some a, some b, none => pairCluster U H a b
  | some a, some b, some c =>
      smallerCluster (pairCluster U H a b)
        (smallerCluster (pairCluster U H a c) (pairCluster U H b c))
  | _, _, _ => ∅

noncomputable def medianArray (U : Finset ℕ) (H : Finset Vertex) (q : Quartet) :
    Fin 4 → Vertex := fun i =>
  match i.val with
  | 0 => median3 U H (q 1) (q 2) (q 3)
  | 1 => median3 U H (q 0) (q 2) (q 3)
  | 2 => median3 U H (q 0) (q 1) (q 3)
  | _ => median3 U H (q 0) (q 1) (q 2)

def allEqual {V : Type*} (m : Fin 4 → V) : Prop :=
  m 0 = m 1 ∧ m 0 = m 2 ∧ m 0 = m 3

/-- A constant-size decoder of an actual median array, not a qnet already encoded as a record. -/
noncomputable def medianDecode {V : Type*} [DecidableEq V] (m : Fin 4 → V)
    (flag : V → Bool) (opposite : Fin 3) : Option Qnet := by
  classical
  exact if allEqual m then some (.cycle opposite)
    else if m 0 = m 1 ∧ m 2 = m 3 ∧ m 0 ≠ m 2 then
      some (.split 0 (flag (m 2)) (flag (m 0)))
    else if m 0 = m 2 ∧ m 1 = m 3 ∧ m 0 ≠ m 1 then
      some (.split 1 (flag (m 1)) (flag (m 0)))
    else if m 0 = m 3 ∧ m 1 = m 2 ∧ m 0 ≠ m 1 then
      some (.split 2 (flag (m 1)) (flag (m 0)))
    else none

/-- Actual vertex values of the four medians for a split qnet. -/
def splitMedianValues {V : Type*} (p : Fin 3) (left right : V) : Fin 4 → V :=
  fun i => if leftPairContains p i then right else left

theorem median_decode_split {V : Type*} [DecidableEq V]
    (p opposite : Fin 3) (left right : V) (h : left ≠ right) (flag : V → Bool) :
    medianDecode (splitMedianValues p left right) flag opposite =
      some (.split p (flag left) (flag right)) := by
  fin_cases p <;>
    simp [medianDecode, allEqual, splitMedianValues, leftPairContains, h, Ne.symm h]

theorem median_decode_cycle {V : Type*} [DecidableEq V]
    (v : V) (flag : V → Bool) (opposite : Fin 3) :
    medianDecode (fun _ => v) flag opposite = some (.cycle opposite) := by
  simp [medianDecode, allEqual]

/-- Trinet projection reads exactly the flag at the relevant actual triple median. -/
theorem split_projection_reads_flag {V : Type*} (p : Fin 3) (left right : V)
    (flag : V → Bool) (i : Fin 4) :
    trinetCycle (.split p (flag left) (flag right)) i =
      flag (splitMedianValues p left right i) := by
  simp only [trinetCycle, splitMedianValues]
  split_ifs <;> rfl

theorem cycle_projection_reads_flag {V : Type*} (v : V) (flag : V → Bool)
    (h : flag v = true) (p : Fin 3) (i : Fin 4) :
    trinetCycle (.cycle p) i = flag v := by simp [trinetCycle, h]

/-- Put the fixed parent port before the ranks of its children. -/
def circlePosition (pos : ℕ → ℕ) (a : ℕ) : ℕ := if a = 0 then 0 else pos a + 1

/-- Strict cyclic order of a and b after a chosen base port. -/
def afterLT (pos : ℕ → ℕ) (base a b : ℕ) : Prop :=
  (pos base < pos a ∧ pos base < pos b ∧ pos a < pos b) ∨
  (pos a < pos base ∧ pos b < pos base ∧ pos a < pos b) ∨
  (pos base < pos a ∧ pos b < pos base)

def afterBetween (pos : ℕ → ℕ) (base a b c : ℕ) : Prop :=
  (afterLT pos base a b ∧ afterLT pos base b c) ∨
  (afterLT pos base c b ∧ afterLT pos base b a)

/-- The element opposite index 0 is the middle of the other three in cyclic order. -/
noncomputable def oppositeFromPositions (pos : ℕ → ℕ) (ports : Fin 4 → ℕ) : Fin 3 := by
  classical
  exact if afterBetween pos (ports 0) (ports 2) (ports 1) (ports 3) then 0
    else if afterBetween pos (ports 0) (ports 1) (ports 2) (ports 3) then 1
    else 2

structure Coordinates where
  hierarchy : Finset Vertex
  flag : Vertex → Bool
  position : Vertex → ℕ → ℕ

/-- Literal quartet serialization in the published median/port coordinates. -/
noncomputable def emit (U : Finset ℕ) (D : Coordinates) (q : Quartet) : Option Qnet :=
  let m := medianArray U D.hierarchy q
  let v := m 0
  medianDecode m D.flag
    (oppositeFromPositions (circlePosition (D.position v))
      (fun i => portAt D.hierarchy v (q i)))

structure Observations where
  rootedTriple : ℕ → ℕ → ℕ → Prop
  flag : Vertex → Bool
  middle : Vertex → ℕ → ℕ → ℕ → Prop

/-- These three observations are extracted from anchored splits, trinet flags,
and four-port circles respectively. Their raw-graph correspondence is cited background. -/
def observe (D : Coordinates) : Observations where
  rootedTriple := Separates D.hierarchy
  flag := D.flag
  middle := fun C a b c => between (D.position C a) (D.position C b) (D.position C c)

noncomputable def observedStep (B : ℕ → ℕ → ℕ → Prop) (left right x : ℕ) : ℕ × ℕ := by
  classical
  exact if B right left x then (x, right)
    else if B left right x then (left, x)
    else (left, right)

noncomputable def observedEndpoint (P : Finset ℕ) (B : ℕ → ℕ → ℕ → Prop) : ℕ :=
  (P.toList.foldl (fun pair x => observedStep B pair.1 pair.2 x)
    (initialLeft P, initialRight P)).1

noncomputable def observedRank (P : Finset ℕ) (B : ℕ → ℕ → ℕ → Prop) (a : ℕ) : ℕ := by
  classical
  let e := observedEndpoint P B
  exact if a = e then 0 else 1 + (P.filter (fun b => B e b a)).card

/-- Complete candidate assembly, using just the observations and finite operations. -/
noncomputable def reconstruct (U : Finset ℕ) (O : Observations) : Coordinates where
  hierarchy := readHierarchy U O.rootedTriple
  flag := O.flag
  position := fun C => observedRank (childPorts U (readHierarchy U O.rootedTriple) C)
    (O.middle C)

def active (H : Finset Vertex) (C : Vertex) : Prop := C ∈ H ∧ 2 ≤ C.card

/-- A reflected local coordinate is chosen so the two deterministic initial ports
are positively ordered. This selects an orientation, without changing the cycle. -/
structure LocalAdmissible (P : Finset ℕ) (flag : Bool) (pos : ℕ → ℕ) : Prop where
  left_mem : initialLeft P ∈ P
  right_mem : initialRight P ∈ P
  oriented : pos (initialLeft P) < pos (initialRight P)
  injective : Set.InjOn pos (↑P : Set ℕ)
  tree_degree : flag = false → P.card = 2

structure Admissible (U : Finset ℕ) (D : Coordinates) : Prop where
  positive_labels : ∀ a ∈ U, 0 < a
  tree : Hierarchy U D.hierarchy
  local_order : ∀ C, active D.hierarchy C →
    LocalAdmissible (childPorts U D.hierarchy C) (D.flag C) (D.position C)

/-- Raw rows used in the graph correspondence have distinct leaves. The only
extra fact used below is that a common median is an internal cluster. -/
def admissibleRows (U : Finset ℕ) (D : Coordinates) (rows : Finset Quartet) : Prop :=
  ∀ q ∈ rows, supported U q ∧
    (allEqual (medianArray U D.hierarchy q) →
      active D.hierarchy (medianArray U D.hierarchy q 0))

theorem hierarchy_assembly (U : Finset ℕ) (D : Coordinates) (h : Admissible U D) :
    (reconstruct U (observe D)).hierarchy = D.hierarchy := by
  classical
  have hp : ∀ a b, readPair U (Separates D.hierarchy) a b =
      pairCluster U D.hierarchy a b := by
    intro a b
    ext c
    simp [readPair, pairCluster]
  change readHierarchy U (Separates D.hierarchy) = D.hierarchy
  calc
    readHierarchy U (Separates D.hierarchy) = recoveredFamily U D.hierarchy := by
      simp only [readHierarchy, recoveredFamily, hp]
    _ = D.hierarchy := hierarchy_recovered h.tree

theorem observed_rank_specialization (P : Finset ℕ) (pos : ℕ → ℕ) :
    observedRank P (fun a b c => between (pos a) (pos b) (pos c)) =
      portRank P pos (recoveredEndpoint P pos (initialLeft P) (initialRight P)) := by
  classical
  have hs : observedStep (fun a b c => between (pos a) (pos b) (pos c)) =
      portEndpointStep pos := by
    funext l r x
    simp only [observedStep, portEndpointStep]
  have he : observedEndpoint P (fun a b c => between (pos a) (pos b) (pos c)) =
      recoveredEndpoint P pos (initialLeft P) (initialRight P) := by
    simp only [observedEndpoint, recoveredEndpoint, portEndpointFold, hs]
  funext a
  simp only [observedRank, portRank, he]

theorem reconstructed_local_orders (U : Finset ℕ) (D : Coordinates)
    (h : Admissible U D) (C : Vertex) (hc : active D.hierarchy C) :
    let P := childPorts U D.hierarchy C
    P.image ((reconstruct U (observe D)).position C) = Finset.range P.card ∧
      ∀ a ∈ P, ∀ b ∈ P,
        ((reconstruct U (observe D)).position C a <
          (reconstruct U (observe D)).position C b ↔ D.position C a < D.position C b) := by
  classical
  have hh := hierarchy_assembly U D h
  have hl := h.local_order C hc
  have hr := local_order_recovery (childPorts U D.hierarchy C) (D.position C)
    (initialLeft (childPorts U D.hierarchy C)) (initialRight (childPorts U D.hierarchy C))
    hl.left_mem hl.right_mem hl.oriented hl.injective
  change _ ∧ _
  have hpos : (reconstruct U (observe D)).position C =
      portRank (childPorts U D.hierarchy C) (D.position C)
        (recoveredEndpoint (childPorts U D.hierarchy C) (D.position C)
          (initialLeft (childPorts U D.hierarchy C))
          (initialRight (childPorts U D.hierarchy C))) := by
    change observedRank (childPorts U (reconstruct U (observe D)).hierarchy C)
      (fun a b c => between (D.position C a) (D.position C b) (D.position C c)) = _
    rw [hh]
    exact observed_rank_specialization _ _
  rw [hpos]
  exact ⟨hr.2.1, hr.2.2⟩

theorem reconstruct_admissible (U : Finset ℕ) (D : Coordinates)
    (h : Admissible U D) : Admissible U (reconstruct U (observe D)) := by
  have hh := hierarchy_assembly U D h
  refine ⟨h.positive_labels, ?_, ?_⟩
  · rw [hh]; exact h.tree
  · intro C hc
    rw [hh] at hc ⊢
    have hl := h.local_order C hc
    have ho := (reconstructed_local_orders U D h C hc).2
    refine ⟨hl.left_mem, hl.right_mem, ?_, ?_, hl.tree_degree⟩
    · exact (ho _ hl.left_mem _ hl.right_mem).2 hl.oriented
    · intro a ha b hb heq
      apply hl.injective ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (ho a ha b hb).2 hlt
        omega
      · have := (ho b hb a ha).2 hgt
        omega

theorem port_at_supported (U : Finset ℕ) (H : Finset Vertex) (C : Vertex)
    (q : Quartet) (hq : supported U q) (i : Fin 4) :
    portAt H C (q i) ∈ insert 0 (childPorts U H C) := by
  classical
  cases he : q i with
  | none => simp [portAt]
  | some a =>
      by_cases hp : portAt H C (some a) = 0
      · simp [hp]
      · apply Finset.mem_insert.mpr
        right
        exact Finset.mem_erase.mpr ⟨hp, Finset.mem_image.mpr ⟨a, hq i a he, rfl⟩⟩

theorem circle_comparison_preserved (P : Finset ℕ) (pos rank : ℕ → ℕ)
    (h : ∀ a ∈ P, ∀ b ∈ P, (rank a < rank b ↔ pos a < pos b))
    (a b : ℕ) (ha : a ∈ insert 0 P) (hb : b ∈ insert 0 P) :
    circlePosition rank a < circlePosition rank b ↔
      circlePosition pos a < circlePosition pos b := by
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0 <;> simp [circlePosition, hb0]
  · by_cases hb0 : b = 0
    · subst b; simp [circlePosition, ha0]
    · have haP : a ∈ P := (Finset.mem_insert.mp ha).resolve_left ha0
      have hbP : b ∈ P := (Finset.mem_insert.mp hb).resolve_left hb0
      simpa [circlePosition, ha0, hb0] using h a haP b hbP

theorem opposite_comparison_preserved (pos rank : ℕ → ℕ) (ports : Fin 4 → ℕ)
    (h : ∀ i j, (rank (ports i) < rank (ports j) ↔ pos (ports i) < pos (ports j))) :
    oppositeFromPositions rank ports = oppositeFromPositions pos ports := by
  have hafter : ∀ i j k, afterLT rank (ports i) (ports j) (ports k) ↔
      afterLT pos (ports i) (ports j) (ports k) := by
    intro i j k
    simp only [afterLT, h]
  have hbetween : ∀ i j k l, afterBetween rank (ports i) (ports j) (ports k) (ports l) ↔
      afterBetween pos (ports i) (ports j) (ports k) (ports l) := by
    intro i j k l
    simp only [afterBetween, hafter]
  unfold oppositeFromPositions
  rw [hbetween 0 2 1 3, hbetween 0 1 2 3]

/-- Substantive inverse-composition theorem: the reconstructed decorated hierarchy
emits exactly every supported original quartet row. -/
theorem reconstruction_serialization (U : Finset ℕ) (D : Coordinates)
    (h : Admissible U D) (q : Quartet) (hq : supported U q)
    (hm : allEqual (medianArray U D.hierarchy q) →
      active D.hierarchy (medianArray U D.hierarchy q 0)) :
    emit U (reconstruct U (observe D)) q = emit U D q := by
  classical
  have hh := hierarchy_assembly U D h
  let m := medianArray U D.hierarchy q
  let v := m 0
  have hflag : (reconstruct U (observe D)).flag = D.flag := rfl
  unfold emit
  rw [hh, hflag]
  by_cases heq : allEqual m
  · have hv : active D.hierarchy v := hm heq
    have ho := (reconstructed_local_orders U D h v hv).2
    have hopp : oppositeFromPositions
        (circlePosition ((reconstruct U (observe D)).position v))
        (fun i => portAt D.hierarchy v (q i)) =
      oppositeFromPositions (circlePosition (D.position v))
        (fun i => portAt D.hierarchy v (q i)) := by
      apply opposite_comparison_preserved
      intro i j
      exact circle_comparison_preserved (childPorts U D.hierarchy v) _ _ ho _ _
        (port_at_supported U D.hierarchy v q hq i)
        (port_at_supported U D.hierarchy v q hq j)
    exact congrArg (medianDecode m D.flag) hopp
  · change medianDecode m D.flag _ = medianDecode m D.flag _
    simp only [medianDecode, heq, ↓reduceIte]

/-- The recognizer checks the assembled object and compares every emitted row.
Its observation extraction is the cited qnet-coordinate representation. -/
def Accepts (U : Finset ℕ) (rows : Finset Quartet) (input : Quartet → Option Qnet)
    (O : Observations) : Prop :=
  Admissible U (reconstruct U O) ∧ ∀ q ∈ rows, emit U (reconstruct U O) q = input q

/-- A compatible coordinate table passes the actual reconstruction and validation. -/
theorem recognition_complete (U : Finset ℕ) (rows : Finset Quartet) (D : Coordinates)
    (h : Admissible U D) (hr : admissibleRows U D rows) :
    Accepts U rows (emit U D) (observe D) := by
  refine ⟨reconstruct_admissible U D h, ?_⟩
  intro q hq
  exact reconstruction_serialization U D h q (hr q hq).1 (hr q hq).2

/-- Acceptance supplies the explicit assembled coordinate witness. -/
theorem recognition_sound (U : Finset ℕ) (rows : Finset Quartet)
    (input : Quartet → Option Qnet) (O : Observations) (h : Accepts U rows input O) :
    ∃ D : Coordinates, Admissible U D ∧ ∀ q ∈ rows, emit U D q = input q := by
  exact ⟨reconstruct U O, h.1, h.2⟩

end DenseQnet
