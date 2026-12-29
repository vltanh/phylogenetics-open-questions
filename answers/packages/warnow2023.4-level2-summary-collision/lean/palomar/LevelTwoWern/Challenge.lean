module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace LevelTwoWern

open scoped BigOperators
open Relation

abbrev Arc := ℕ × ℕ

structure Network where
  vertices : Finset ℕ
  leaves : Finset ℕ
  root : ℕ
  genetic : Finset Arc
  contacts : Finset Arc

def Incident (contact : Arc) (x : ℕ) : Prop :=
  contact.1 = x ∨ contact.2 = x

def Outdegree (N : Network) (x : ℕ) : ℕ :=
  (N.genetic.filter (fun e => e.1 = x)).card

def Valid (N : Network) : Prop :=
  N.root ∈ N.vertices ∧ N.leaves ⊆ N.vertices.erase N.root ∧
  (∀ e ∈ N.genetic ∪ N.contacts, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices ∧ e.1 ≠ e.2) ∧
  (∀ e ∈ N.contacts, e.1 ∉ N.leaves ∧ e.2 ∉ N.leaves ∧
    e.1 ≠ N.root ∧ e.2 ≠ N.root ∧ e ∉ N.genetic ∧ (e.2, e.1) ∉ N.genetic) ∧
  (∀ e ∈ N.contacts, ∀ f ∈ N.contacts, e ≠ f →
    ¬ ∃ x, Incident e x ∧ Incident f x) ∧
  (∀ x, (x, N.root) ∉ N.genetic) ∧
  (∀ x ∈ N.vertices.erase N.root, ∃! y, (y, x) ∈ N.genetic) ∧
  Outdegree N N.root = 2 ∧ (∀ x ∈ N.leaves, Outdegree N x = 0) ∧
  (∀ x ∈ N.vertices.erase N.root \ N.leaves,
    ((∃ e ∈ N.contacts, Incident e x) ∧ Outdegree N x = 1) ∨
    ((∀ e ∈ N.contacts, ¬ Incident e x) ∧ Outdegree N x = 2)) ∧
  ∃ time : ℕ → ℕ, (∀ e ∈ N.genetic, time e.1 < time e.2) ∧
    (∀ e ∈ N.contacts, time e.1 = time e.2)

def RawAdj (N : Network) (a b : ℕ) : Prop :=
  (a, b) ∈ N.genetic ∪ N.contacts ∨ (b, a) ∈ N.genetic ∪ N.contacts

def UAdj (N : Network) (a b : ℕ) : Prop :=
  a ∈ N.vertices.erase N.root ∧ b ∈ N.vertices.erase N.root ∧ a ≠ b ∧
    (RawAdj N a b ∨ RawAdj N a N.root ∧ RawAdj N N.root b)

def UnrootedIso (N M : Network) : Prop :=
  N.leaves = M.leaves ∧ ∃ f : ℕ → ℕ,
    Set.BijOn f (N.vertices.erase N.root : Set ℕ) (M.vertices.erase M.root : Set ℕ) ∧
      (∀ x ∈ N.leaves, f x = x) ∧
      ∀ a ∈ N.vertices.erase N.root, ∀ b ∈ N.vertices.erase N.root,
        UAdj N a b ↔ UAdj M (f a) (f b)

def Cycle (N : Network) (cycle : List ℕ) : Prop :=
  ∃ a rest, cycle = a :: rest ∧ 3 ≤ cycle.length ∧ cycle.Nodup ∧
    (cycle ++ [a]).IsChain (UAdj N)

def InCycle (N : Network) (a b : ℕ) : Prop :=
  ∃ rest, Cycle N (a :: b :: rest)

def GirthSix (N : Network) : Prop :=
  ∀ cycle, Cycle N cycle → 6 ≤ cycle.length

noncomputable def Blob (N : Network) (a : ℕ) : Finset ℕ := by
  classical
  exact (N.vertices.erase N.root).filter (fun b => ReflTransGen (InCycle N) a b)

noncomputable def Rank (N : Network) (a : ℕ) : ℕ := by
  classical
  let B := Blob N a
  let E := (B ×ˢ B).filter (fun e => e.1 < e.2 ∧ UAdj N e.1 e.2)
  exact E.card + 1 - B.card

def ExactLevelTwo (N : Network) : Prop :=
  (∀ a ∈ N.vertices.erase N.root, Rank N a ≤ 2) ∧
  ∃ a ∈ N.vertices.erase N.root, Rank N a = 2

inductive Transfer where
  | zero | forward | backward
  deriving DecidableEq, Fintype

abbrev History := Arc → Transfer

def Receives (c : Arc) (h : History) (x : ℕ) : Prop :=
  (h c = .forward ∧ x = c.2) ∨ (h c = .backward ∧ x = c.1)

def IsContactArc (c : Arc) (h : History) (a b : ℕ) : Prop :=
  (h c = .forward ∧ (a, b) = c) ∨
  (h c = .backward ∧ (b, a) = c)

def Switch (N : Network) (h : History) (a b : ℕ) : Prop :=
  ((a, b) ∈ N.genetic ∧ ¬ ∃ c ∈ N.contacts, Receives c h b) ∨
  ∃ c ∈ N.contacts, IsContactArc c h a b

def Descends (N : Network) (h : History) (x : ℕ) (C : Finset ℕ) : Prop :=
  C ⊆ N.leaves ∧ ∀ y ∈ N.leaves, y ∈ C ↔ ReflTransGen (Switch N h) x y

def Clades (N : Network) : Set (Finset ℕ) :=
  {C | C.Nonempty ∧ ∃ h a b, Switch N h a b ∧ Descends N h b C}

def GainSets (N : Network) : Set (Finset ℕ) :=
  {C | C.Nonempty ∧ ∃ h a b, (a, b) ∈ N.genetic ∧
    Switch N h a b ∧ Descends N h b C}

def SplitSides (N : Network) : Set (Finset ℕ) :=
  {C | C.Nonempty ∧ C ⊂ N.leaves ∧
    (C ∈ Clades N ∨ N.leaves \ C ∈ Clades N)}

def Displays (N : Network) (a b c d : ℕ) : Prop :=
  ({a,b,c,d} : Finset ℕ).card = 4 ∧ {a,b,c,d} ⊆ N.leaves ∧
  ∃ S ∈ SplitSides N, a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S

def ThreeStatePattern (N : Network) (tip : ℕ → Fin 3) : Prop :=
  ∃ (h : History) (state : ℕ → Fin 3),
    (∀ x ∈ N.leaves, state x = tip x) ∧
    (∀ c ∈ N.contacts, h c ≠ .zero → state c.1 = state c.2) ∧
    ∀ x ∈ N.vertices, ∀ y ∈ N.vertices, state x = state y →
      -- Every realized state has a connected set of vertices in the switched tree.
      ReflTransGen (fun a b => (Switch N h a b ∨ Switch N h b a) ∧ state a = state b) x y

def firstNet : Network :=
  ⟨Finset.range 17, Finset.range 7, 16,
    {(16,7),(16,9),(7,10),(7,13),(9,0),(9,8),(10,1),(13,4),
      (13,14),(8,12),(8,15),(14,5),(12,3),(12,11),(15,6),(11,2)},
    {(10,11),(14,15)}⟩

/-- The exchange of leaf labels that produces the second scaffold. -/
def exchange (x : ℕ) : ℕ :=
  match x with
  | 1 => 5
  | 2 => 6
  | 5 => 1
  | 6 => 2
  | _ => x

def secondNet : Network :=
  {firstNet with genetic := firstNet.genetic.image (fun e => (exchange e.1, exchange e.2))}

def separatingPattern (a : ℕ) : Fin 3 :=
  if a < 2 then 0 else if a < 4 then 1 else 2

def graftOne (N : Network) (leaf interior : ℕ) : Network :=
  {N with
    vertices := insert leaf (insert interior N.vertices)
    leaves := insert leaf N.leaves
    genetic := (N.genetic.filter (fun e => e.2 ≠ 0)) ∪
      ((N.genetic.filter (fun e => e.2 = 0)).image (fun e => (e.1, interior))) ∪
      {(interior, 0), (interior, leaf)}}

def graft (N : Network) : ℕ → Network
  | 0 => N
  | k + 1 => graftOne (graft N k) (17 + 2*k) (18 + 2*k)

abbrev TwoSwitches := Transfer × Transfer

def basicHistory (switches : TwoSwitches) : History :=
  fun arc => if arc = (10,11) then switches.1 else switches.2

def GainOrConstant (N : Network) (h : TwoSwitches) (e : Option Arc) (C : Finset ℕ) : Prop :=
  (e = none ∧ C = ∅) ∨ ∃ a b, e = some (a,b) ∧ (a,b) ∈ N.genetic ∧
    Switch N (basicHistory h) a b ∧ Descends N (basicHistory h) b C ∧ C.Nonempty

abbrev JointGain := TwoSwitches → Option Arc → ℚ

def gainEvents (N : Network) : Finset (Option Arc) :=
  insert none (N.genetic.image some)

def PositiveJointGain (N : Network) (p : JointGain) : Prop :=
  (∀ h, (gainEvents N).sum (p h) = 1 / 9) ∧
  (∀ h e C, GainOrConstant N h e C → 0 < p h e) ∧
  ∀ h e, (∀ C, ¬ GainOrConstant N h e C) → p h e = 0

noncomputable def ObservedGain (N : Network) (p : JointGain) (C : Finset ℕ) : ℚ := by
  classical
  exact Finset.univ.sum (fun h =>
    ((gainEvents N).filter (fun e => GainOrConstant N h e C)).sum (p h))

end LevelTwoWern
-- END SHARED DEFINITIONS

namespace LevelTwoWernChallenge

open LevelTwoWern

/-- Theorem 1, the common clade union and different unrooted seven-port graphs. -/
theorem seven_port_collision :
    Valid firstNet ∧ Valid secondNet ∧ ExactLevelTwo firstNet ∧ ExactLevelTwo secondNet ∧
    GirthSix firstNet ∧ GirthSix secondNet ∧ ¬ UnrootedIso firstNet secondNet ∧
    Clades firstNet = Clades secondNet ∧ GainSets firstNet = GainSets secondNet ∧
    ∀ a b c d, Displays firstNet a b c d ↔ Displays secondNet a b c d := by
  sorry

/-- Theorem 1, grafting at the short port yields witnesses for every larger size. -/
theorem grafted_collision (k : ℕ) :
    let N := graft firstNet k
    let M := graft secondNet k
    N.leaves.card = 7 + k ∧ N.leaves = M.leaves ∧
    Valid N ∧ Valid M ∧ ExactLevelTwo N ∧ ExactLevelTwo M ∧
    GirthSix N ∧ GirthSix M ∧ ¬ UnrootedIso N M ∧ Clades N = Clades M ∧
    GainSets N = GainSets M ∧
    ∀ a b c d, Displays N a b c d ↔ Displays M a b c d := by
  sorry

/-- Lemma 2, the port-count obstruction for fewer than six leaves. -/
theorem level_two_needs_six (N : Network) (valid : Valid N)
    (level : ExactLevelTwo N) (girth : GirthSix N) : 6 ≤ N.leaves.card := by
  sorry

/-- Theorem 3, sharpness of the quartet collision within the stated graph class. -/
theorem six_leaf_quartets_determine_unrooted_graph (N M : Network)
    (validN : Valid N) (validM : Valid M) (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays N a b c d ↔ Displays M a b c d) :
    UnrootedIso N M := by
  sorry

/-- Theorem 4, the three-state leaf pattern retains information discarded by the unions. -/
theorem three_states_separate :
    ThreeStatePattern firstNet separatingPattern ∧ ¬ ThreeStatePattern secondNet separatingPattern := by
  sorry

/-- The conditional single-gain construction leaves the two observed binary laws equal. -/
theorem conditional_one_gain_collision :
    ∃ p q : JointGain, PositiveJointGain firstNet p ∧ PositiveJointGain secondNet q ∧
      ∀ C, ObservedGain firstNet p C = ObservedGain secondNet q C := by
  sorry

/-- The cut obstruction only uses the paired observations at leaves zero through five. -/
theorem six_observations (tip : ℕ → Fin 3) (h01 : tip 1 = tip 0)
    (h23 : tip 2 = tip 3) (h45 : tip 4 = tip 5) (d12 : tip 1 ≠ tip 2) (d14 : tip 1 ≠ tip 4) :
    ¬ ThreeStatePattern secondNet tip := by
  sorry

end LevelTwoWernChallenge
