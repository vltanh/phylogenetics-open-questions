import DisplayedOrder.Tree

namespace DisplayedOrder

abbrev Q := Fin 3
abbrev Taxon4 := Fin 4

abbrev quartetIndex (i : ℕ) : Q := @Fin.ofNat 3 ⟨Nat.succ_ne_zero 2⟩ i

abbrev quartetTaxon (i : ℕ) : Taxon4 := @Fin.ofNat 4 ⟨Nat.succ_ne_zero 3⟩ i

def side (q : Q) (a : Taxon4) : Bool := match q.val with
  | 0 => decide (a.val < 2)
  | 1 => decide (a.val % 2 = 0)
  | _ => decide (a.val = 0 ∨ a.val = 3)

def pairTopology (a b : Taxon4) : Q :=
  if side (quartetIndex 0) a = side (quartetIndex 0) b then quartetIndex 0
  else if side (quartetIndex 1) a = side (quartetIndex 1) b then quartetIndex 1
  else quartetIndex 2

def crosses (q : Q) : List Taxon4 → Prop
  | [a,b,c,d] => side q a = side q c ∧ side q b = side q d ∧ side q a ≠ side q b
  | _ => False

instance (q : Q) (xs : List Taxon4) : Decidable (crosses q xs) := by
  unfold crosses
  split <;> infer_instance

def allowed (q : Q) (xs : List Taxon4) : Prop := ¬ crosses q xs

instance (q : Q) (xs : List Taxon4) : Decidable (allowed q xs) :=
  inferInstanceAs (Decidable (¬ crosses q xs))

structure Frame (V : Type) where
  u : V
  v : V
  base : Q
  forbidden : Q

def base4 (k : Fin 5) (a b c d : Taxon4) : Q :=
  if k.val = 0 ∨ k.val = 2 then pairTopology a b
  else if k.val = 1 ∨ k.val = 3 then pairTopology b c
  else pairTopology c d

def frame4 {V : Type} : Tree Taxon4 V → Option (Frame V)
  | .node _ (.node s (.node t (.leaf a) (.leaf b)) (.leaf c)) (.leaf d) =>
      some ⟨s,t,pairTopology a b,pairTopology a c⟩
  | .node _ (.node s (.leaf a) (.node t (.leaf b) (.leaf c))) (.leaf d) =>
      some ⟨s,t,pairTopology b c,pairTopology a c⟩
  | .node _ (.node s (.leaf a) (.leaf b)) (.node t (.leaf c) (.leaf d)) =>
      some ⟨s,t,pairTopology a b,pairTopology a c⟩
  | .node _ (.leaf a) (.node s (.node t (.leaf b) (.leaf c)) (.leaf d)) =>
      some ⟨s,t,pairTopology b c,pairTopology a c⟩
  | .node _ (.leaf a) (.node s (.leaf b) (.node t (.leaf c) (.leaf d))) =>
      some ⟨s,t,pairTopology c d,pairTopology a c⟩
  | _ => none

def bits3 (r s t : Bool) (i : Fin 3) : Bool :=
  match i.val with
  | 0 => r
  | 1 => s
  | _ => t

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
/-- The finite table checks the distinct labelings of all five ordered shapes,
all three rotation bits and all three requested quartet topologies. -/
theorem finite_rotation_table :
    ∀ (k : Fin 5) (a b c d : Taxon4) (r s t : Bool) (q : Q),
    [a,b,c,d].Nodup →
    (allowed q (Tree.word (bits3 r s t) (Tree.shape4 k a b c d 0 1 2)) ↔
      q = base4 k a b c d ∨ Bool.xor s t = decide (q = pairTopology a c)) := by
  decide +kernel

theorem frame4_shape {V : Type} (k : Fin 5) (a b c d : Taxon4) (r s t : V) :
    frame4 (Tree.shape4 k a b c d r s t) =
      some ⟨s,t,base4 k a b c d,pairTopology a c⟩ := by
  fin_cases k <;> rfl

theorem frame4_exists {V : Type} (z : Tree Taxon4 V) (h : Tree.count z = 4) :
    ∃ f, frame4 z = some f := by
  obtain ⟨k,a,b,c,d,r,s,t,rfl⟩ := Tree.four_shape z h
  exact ⟨_, frame4_shape k a b c d r s t⟩

/-- Literal pruning to four leaves, followed by a two-rotation XOR. -/
theorem four_rotation {V : Type} (z : Tree Taxon4 V) (h : Tree.count z = 4)
    (hn : (Tree.leaves z).Nodup) (f : Frame V) (hf : frame4 z = some f)
    (b : V → Bool) (q : Q) :
    allowed q (Tree.word b z) ↔
      q = f.base ∨ Bool.xor (b f.u) (b f.v) = decide (q = f.forbidden) := by
  obtain ⟨k,a,c,d,e,r,s,t,rfl⟩ := Tree.four_shape z h
  rw [frame4_shape] at hf
  have he : f = ⟨s,t,base4 k a c d e,pairTopology a d⟩ := Option.some.inj hf.symm
  subst f
  have hnd : [a,c,d,e].Nodup := by
    fin_cases k <;> simpa [Tree.shape4, Tree.leaves] using hn
  have ht := finite_rotation_table k a c d e (b r) (b s) (b t) q hnd
  have hword : Tree.word b (Tree.shape4 k a c d e r s t) =
      Tree.word (bits3 (b r) (b s) (b t)) (Tree.shape4 k a c d e 0 1 2) := by
    fin_cases k <;> rfl
  rw [hword]
  exact ht

structure Edge (V : Type) where
  u : V
  v : V
  parity : Bool
  deriving DecidableEq

def Meets {V : Type} (es : List (Edge V)) (b : V → Bool) : Prop :=
  ∀ e ∈ es, Bool.xor (b e.u) (b e.v) = e.parity

structure Check (L : Type) where
  select : L → Option Taxon4
  quartet : Q

def Check.valid {L V : Type} (t : Tree L V) (c : Check L) : Prop :=
  ∃ z, Tree.prune c.select t = some z ∧ Tree.count z = 4 ∧ (Tree.leaves z).Nodup

def reduced {L V : Type} (t : Tree L V) (c : Check L) : Tree Taxon4 V :=
  (Tree.prune c.select t).getD (.leaf (quartetTaxon 0))

def getFrame {L V : Type} (v0 : V) (t : Tree L V) (c : Check L) : Frame V :=
  (frame4 (reduced t c)).getD ⟨v0, v0, quartetIndex 0, quartetIndex 0⟩

def edgeFor {L V : Type} (v0 : V) (t : Tree L V) (c : Check L) : Option (Edge V) :=
  let f := getFrame v0 t c
  if c.quartet = f.base then none
  else some ⟨f.u,f.v,decide (c.quartet = f.forbidden)⟩

def generated {L V : Type} (v0 : V) (t : Tree L V) (cs : List (Check L)) : List (Edge V) :=
  cs.filterMap (edgeFor v0 t)

def Admissible {L V : Type} (t : Tree L V) (cs : List (Check L)) (b : V → Bool) : Prop :=
  ∀ c ∈ cs, allowed c.quartet ((Tree.word b t).filterMap c.select)

def optionMeets {V : Type} (oe : Option (Edge V)) (b : V → Bool) : Prop :=
  match oe with
  | none => True
  | some e => Bool.xor (b e.u) (b e.v) = e.parity

theorem one_check_iff {L V : Type} (v0 : V) (t : Tree L V) (c : Check L)
    (hc : Check.valid t c) (b : V → Bool) :
    allowed c.quartet ((Tree.word b t).filterMap c.select) ↔
      optionMeets (edgeFor v0 t c) b := by
  obtain ⟨z,hz,hcount,hn⟩ := hc
  obtain ⟨f,hf⟩ := frame4_exists z hcount
  have hr : reduced t c = z := by simp [reduced,hz]
  have hg : getFrame v0 t c = f := by simp [getFrame,hr,hf]
  have hw := Tree.prune_word c.select b t
  rw [hz] at hw
  simp only [Tree.optionWord] at hw
  rw [hw, four_rotation z hcount hn f hf b c.quartet]
  by_cases hq : c.quartet = f.base
  · simp [edgeFor,hg,hq,optionMeets]
  · simp [edgeFor,hg,hq,optionMeets]

theorem meets_filterMap {L V : Type} (es : L → Option (Edge V))
    (cs : List L) (b : V → Bool) :
    Meets (cs.filterMap es) b ↔ ∀ c ∈ cs, optionMeets (es c) b := by
  constructor
  · intro h c hc
    cases he : es c with
    | none => trivial
    | some e =>
        exact h e (List.mem_filterMap.mpr ⟨c,hc,he⟩)
  · intro h e he
    obtain ⟨c,hc,hce⟩ := List.mem_filterMap.mp he
    have hh := h c hc
    simpa [hce,optionMeets] using hh

/-- Complete finite reduction for any valid quartet constraints on any tagged
binary tree, with no assumption about the number of leaves. -/
theorem rotation_reduction {L V : Type} (v0 : V) (t : Tree L V)
    (cs : List (Check L)) (hc : ∀ c ∈ cs, Check.valid t c) (b : V → Bool) :
    Admissible t cs b ↔ Meets (generated v0 t cs) b := by
  rw [generated,meets_filterMap]
  constructor
  · intro h c hmem
    exact (one_check_iff v0 t c (hc c hmem) b).mp (h c hmem)
  · intro h c hmem
    exact (one_check_iff v0 t c (hc c hmem) b).mpr (h c hmem)

end DisplayedOrder
