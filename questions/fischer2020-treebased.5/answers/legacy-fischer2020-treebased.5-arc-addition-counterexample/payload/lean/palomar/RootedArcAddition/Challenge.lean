import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace RootedArcAddition

abbrev Reach {V : Type*} (E : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen E

def AddArc {V : Type*} (E : V → V → Prop) (s t : V) (u v : V) : Prop :=
  E u v ∨ (u = s ∧ v = t)

def Inserted {V : Type*} (R : V → V → Prop) (s t : V) (u v : V) : Prop :=
  R u v ∨ (R u s ∧ R t v)

def Antichain {V : Type*} (R : V → V → Prop) (A : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → u ≠ v → ¬R u v

def Ordered {V : Type*} (R : V → V → Prop) (A B : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ B → R u v

def NewComparison {V : Type*} (R R' : V → V → Prop) (A : Set V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ¬R u v ∧ R' u v

structure CertifiedStep {V I : Type*} (sets : I → Set V)
    (before after : V → V → Prop) where
  middle : V → V → Prop
  tail : V
  head : V
  trans : ∀ {u v w}, middle u v → middle v w → middle u w
  legal : ¬middle head tail
  subdivision : ∀ i j {u v}, u ∈ sets i → v ∈ sets j →
    (middle u v ↔ before u v)
  insertion : ∀ i j {u v}, u ∈ sets i → v ∈ sets j →
    (after u v ↔ Inserted middle tail head u v)

def Subdivided {V : Type*} (E : V → V → Prop) (a b s : V) (u v : V) : Prop :=
  (E u v ∧ ¬(u = a ∧ v = b)) ∨ (u = a ∧ v = s) ∨ (u = s ∧ v = b)

structure RawStep (E F : ℕ → ℕ → Prop) (count : ℕ) where
  sourceTail : ℕ
  sourceHead : ℕ
  targetTail : ℕ
  targetHead : ℕ
  source : E sourceTail sourceHead
  target : E targetTail targetHead
  different : (sourceTail, sourceHead) ≠ (targetTail, targetHead)
  bounded : ∀ {u v}, E u v → u < count ∧ v < count
  result : ∀ u v, F u v ↔
    AddArc
      (Subdivided (Subdivided E sourceTail sourceHead count)
        targetTail targetHead (count+1)) count (count+1) u v
  loopless : ∀ v, ¬F v v
  acyclic : ∀ {u v}, Reach F u v → Reach F v u → u = v

structure Support (E : ℕ → ℕ → Prop) (count n : ℕ) where
  edge : ℕ → ℕ → Prop
  subset : ∀ {u v}, edge u v → E u v
  bounded : ∀ {u v}, edge u v → u < count ∧ v < count
  uniqueParent : ∀ {u v w}, edge u w → edge v w → u = v
  rank : ℕ → ℕ
  forward : ∀ {u v}, edge u v → rank u < rank v
  leafVertex : Fin n → ℕ
  noExtraLeaf : ∀ u < count, (∀ v, ¬edge u v) → ∃ i, u = leafVertex i

structure Arborescence (E : ℕ → ℕ → Prop) (count root : ℕ)
    (leaves : Finset ℕ) where
  edge : ℕ → ℕ → Prop
  subset : ∀ {u v}, edge u v → E u v
  bounded : ∀ {u v}, edge u v → u < count ∧ v < count
  root_lt : root < count
  root_no_parent : ∀ u, ¬edge u root
  uniqueParent : ∀ {u v w}, edge u w → edge v w → u = v
  parent : ∀ v < count, v ≠ root → ∃ u, edge u v
  rank : ℕ → ℕ
  forward : ∀ {u v}, edge u v → rank u < rank v
  leaf_iff : ∀ u < count, (∀ v, ¬edge u v) ↔ u ∈ leaves

def TreeBased (E : ℕ → ℕ → Prop) (count root : ℕ)
    (leaves : Finset ℕ) : Prop := Nonempty (Arborescence E count root leaves)

/-- Exactly one extra leaf is necessary and sufficient. -/
def LeafSurplusOne (E : ℕ → ℕ → Prop) (count root : ℕ)
    (labels : Finset ℕ) : Prop :=
  (∃ leaves, labels ⊆ leaves ∧ leaves.card = labels.card + 1 ∧
    TreeBased E count root leaves) ∧ ¬TreeBased E count root labels

/-- A legal sequential augmentation together with its final support tree. -/
structure Augmentation (E : ℕ → ℕ → Prop) (base root : ℕ)
    (leaves : Finset ℕ) (k : ℕ) where
  stage : ℕ → ℕ → ℕ → Prop
  initial : stage 0 = E
  steps : ∀ t < k, RawStep (stage t) (stage (t+1)) (base+2*t)
  support : Arborescence (stage k) (base+2*k) root leaves

/-- The minimum number of additions is exactly `k`. -/
def DistanceExactly (E : ℕ → ℕ → Prop) (base root : ℕ)
    (leaves : Finset ℕ) (k : ℕ) : Prop :=
  Nonempty (Augmentation E base root leaves k) ∧
    ∀ j, Augmentation E base root leaves j → k ≤ j

namespace Counterexample

def edgeSet : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5),
      (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9), (8, 9), (9, 10)}
  | 1 => {(0, 1), (0, 12), (1, 3), (1, 11), (2, 3), (2, 4), (3, 5),
      (4, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9), (8, 9), (9, 10),
      (11, 4), (11, 12), (12, 2)}
  | 2 => {(0, 1), (0, 12), (1, 3), (1, 11), (2, 3), (2, 14), (3, 5),
      (4, 6), (5, 7), (5, 13), (6, 7), (6, 8), (7, 9), (8, 9), (9, 10),
      (11, 4), (11, 12), (12, 2), (13, 8), (13, 14), (14, 4)}
  | 3 => {(0, 1), (0, 12), (1, 3), (1, 11), (2, 3), (2, 14), (3, 5),
      (4, 6), (5, 7), (5, 13), (6, 7), (6, 16), (7, 15), (8, 9), (9, 10),
      (11, 4), (11, 12), (12, 2), (13, 8), (13, 14), (14, 4),
      (15, 9), (15, 16), (16, 8)}
  | _ => ∅

def graph (i u v : ℕ) : Prop := (u, v) ∈ edgeSet i

instance (i : ℕ) : DecidableRel (graph i) :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ edgeSet i))

/-- The explicit topological order of the fully augmented network is
0,1,11,12,2,3,5,13,14,4,6,7,15,16,8,9,10. -/
def topRank : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 9 | 5 => 6 | 6 => 10
  | 7 => 11 | 8 => 14 | 9 => 15 | 10 => 16 | 11 => 2 | 12 => 3
  | 13 => 7 | 14 => 8 | 15 => 12 | 16 => 13 | _ => 17

def sourceArc : ℕ → ℕ × ℕ
  | 0 => (1, 4) | 1 => (5, 8) | _ => (7, 9)

def targetArc : ℕ → ℕ × ℕ
  | 0 => (0, 2) | 1 => (2, 4) | _ => (6, 8)

def operation (E : ℕ → ℕ → Prop) (a b c d count : ℕ) : ℕ → ℕ → Prop :=
  AddArc (Subdivided (Subdivided E a b count) c d (count+1)) count (count+1)

instance (E : ℕ → ℕ → Prop) [DecidableRel E] (a b c d count : ℕ) :
    DecidableRel (operation E a b c d count) := by
  intro u v
  unfold operation AddArc Subdivided
  infer_instance

def antichains (i : Fin 3) : Finset ℕ :=
  if i.val = 0 then {1, 2} else if i.val = 1 then {5, 6} else {7, 8}

def level : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3
  | 6 => 3 | 7 => 4 | 8 => 4 | 9 => 5 | _ => 6

def finalTree : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 11), (11, 12), (12, 2), (2, 3), (3, 5), (5, 13),
   (13, 14), (14, 4), (4, 6), (6, 7), (7, 15), (15, 16), (16, 8),
   (8, 9), (9, 10)}

def surplusTree : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7),
   (6, 8), (7, 9), (9, 10)}

def indegree (i v : ℕ) : ℕ := ((edgeSet i).filter (fun e => e.2 = v)).card
def outdegree (i u : ℕ) : ℕ := ((edgeSet i).filter (fun e => e.1 = u)).card

end Counterexample

end RootedArcAddition
-- END SHARED DEFINITIONS

namespace RootedArcAdditionChallenge

open RootedArcAddition

theorem ordered_antichain_lower_bound {base q n k : ℕ} (hn : 0 < n)
    (A : Fin q → Finset ℕ) (stage : ℕ → ℕ → ℕ → Prop)
    (hbound : ∀ i {v}, v ∈ A i → v < base)
    (hsize : ∀ i, n < (A i).card)
    (hinitial : ∀ i, Antichain (Reach (stage 0)) (A i : Set ℕ))
    (hordered : ∀ i j, i < j →
      Ordered (Reach (stage 0)) (A i : Set ℕ) (A j : Set ℕ))
    (steps : ∀ t < k, RawStep (stage t) (stage (t+1)) (base+2*t))
    (support : Support (stage k) (base+2*k) n) : q ≤ k := by
  sorry

theorem fischer_francis_counterexample :
    LeafSurplusOne (Counterexample.graph 0) 11 0 {10} ∧
    DistanceExactly (Counterexample.graph 0) 11 0 {10} 3 := by
  sorry

theorem counterexample_is_binary :
    Counterexample.indegree 0 0 = 0 ∧ Counterexample.outdegree 0 0 = 2 ∧
    Counterexample.indegree 0 10 = 1 ∧ Counterexample.outdegree 0 10 = 0 ∧
    (∀ v : Fin 11, v.val ≠ 0 → v.val ≠ 10 →
      (Counterexample.indegree 0 v.val = 1 ∧ Counterexample.outdegree 0 v.val = 2) ∨
      (Counterexample.indegree 0 v.val = 2 ∧ Counterexample.outdegree 0 v.val = 1)) ∧
    (∀ v < 11, Reach (Counterexample.graph 0) 0 v) ∧
    (∀ v, ¬Counterexample.graph 0 v v) ∧
    (∀ u v, Reach (Counterexample.graph 0) u v →
      Reach (Counterexample.graph 0) v u → u = v) := by
  sorry

end RootedArcAdditionChallenge
