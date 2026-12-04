import Mathlib

set_option autoImplicit false

namespace LocalJoinsChallenge

abbrev Arc (V : Type*) := V → V → Prop
abbrev Columns (V R : Type*) := V → R → ℕ → Prop

def StrictReach {V : Type*} (old : Arc V) : Arc V := Relation.TransGen old

def Reach {V : Type*} (old : Arc V) : Arc V := Relation.ReflTransGen old

def WeakReach {V : Type*} (old : Arc V) : Arc V :=
  Reach (fun a b => old a b ∨ old b a)

def Acyclic {V : Type*} (old : Arc V) : Prop :=
  ∀ v, ¬ StrictReach old v v

def Ordered {V R : Type*} (cols : Columns V R) (old : Arc V) : Prop :=
  ∀ a b r i j, StrictReach old a b → cols a r i → cols b r j → i < j

def CrossOK {V R : Type*} (cols : Columns V R) (old : Arc V) (tail head : V) : Prop :=
  ∀ a b r i j, Reach old a tail → Reach old head b → cols a r i → cols b r j → i < j

def addArc {V : Type*} (old : Arc V) (tail head : V) : Arc V :=
  fun a b => old a b ∨ (a = tail ∧ b = head)

def extend {V : Type*} (old : Arc V) (S : Set (V × V)) : Arc V :=
  fun a b => old a b ∨ (a, b) ∈ S

def collapse {V : Type*} [DecidableEq V] (u v x : V) : V :=
  if x = v then u else x

def collapsedArc {V : Type*} [DecidableEq V] (old : Arc V) (u v : V) : Arc V :=
  fun a b => ∃ x y, old x y ∧ collapse u v x = a ∧ collapse u v y = b

def collapsedCols {V R : Type*} [DecidableEq V]
    (cols : Columns V R) (u v : V) : Columns V R :=
  fun a r i => ∃ x, collapse u v x = a ∧ cols x r i

def Route {V : Type*} (old : Arc V) : List (V × V) → V → V → Prop
  | [], a, b => Reach old a b
  | e :: rest, a, b => Reach old a e.1 ∧ Route old rest e.2 b

def BadPath {V R : Type*} (cols : Columns V R) (old : Arc V) (route : List (V × V)) : Prop :=
  ∃ a b r i j, Route old route a b ∧ cols a r i ∧ cols b r j ∧ j ≤ i

def ForestConnectors {V K : Type*} (comp : V → K) (S : Set (V × V)) : Prop :=
  ∀ e ∈ S, ¬ WeakReach
    (fun a b => ∃ f ∈ S, f ≠ e ∧ comp f.1 = a ∧ comp f.2 = b)
    (comp e.1) (comp e.2)


open scoped BigOperators

theorem oneJoinReachability {V : Type*} (old : Arc V) (tail head a b : V)
    (hDifferent : ¬ WeakReach old tail head) :
    StrictReach (addArc old tail head) a b ↔
      StrictReach old a b ∨ (Reach old a tail ∧ Reach old head b) := by
  sorry

theorem singleJoinOrder {V R : Type*} (cols : Columns V R) (old : Arc V)
    (tail head : V) (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (hDifferent : ¬ WeakReach old tail head) :
    (Acyclic (addArc old tail head) ∧ Ordered cols (addArc old tail head)) ↔
      CrossOK cols old tail head := by
  sorry

theorem mergeOrder {V R : Type*} [DecidableEq V] (cols : Columns V R)
    (old : Arc V) (u v : V) (hUnequal : u ≠ v)
    (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (huv : ¬ StrictReach old u v) (hvu : ¬ StrictReach old v u)
    (hRows : ∀ r i j, cols u r i → cols v r j → False) :
    (Acyclic (collapsedArc old u v) ∧
      Ordered (collapsedCols cols u v) (collapsedArc old u v)) ↔
    (CrossOK cols old u v ∧ CrossOK cols old v u) := by
  sorry

theorem forestPrefixJoins {V K : Type*} (old : Arc V) (comp : V → K)
    (S T : Set (V × V)) (e : V × V)
    (hOld : ∀ a b, old a b → comp a = comp b)
    (hForest : ForestConnectors comp S) (hSubset : T ⊆ S)
    (he : e ∈ S) (hFresh : e ∉ T) :
    ¬ WeakReach (extend old T) e.1 e.2 := by
  sorry

theorem forbiddenPaths {V R : Type*} (cols : Columns V R) (old : Arc V)
    (S : Set (V × V)) (hOld : Ordered cols old) (hNew : Acyclic (extend old S)) :
    Ordered cols (extend old S) ↔
      ∀ route, route ≠ [] → (∀ e ∈ route, e ∈ S) → ¬ BadPath cols old route := by
  sorry

theorem packingLowerBound {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
    (paths : I → Finset E) (weight : E → ℚ) (mass : I → ℚ) (cut : Finset E)
    (hWeight : ∀ e, 0 ≤ weight e) (hMass : ∀ i, 0 ≤ mass i)
    (hHits : ∀ i, ∃ e ∈ cut, e ∈ paths i)
    (hCapacity : ∀ e, (∑ i, if e ∈ paths i then mass i else 0) ≤ weight e) :
    (∑ i, mass i) ≤ ∑ e ∈ cut, weight e := by
  sorry

theorem starAttachmentTruth {V C : Type*}
    (literals : C → Set (V × Bool)) (assignment : V → Bool) :
    (∃ chosen : C → V × Bool,
      (∀ c, chosen c ∈ literals c) ∧
      (∀ c, ¬ assignment (chosen c).1 = Bool.not (chosen c).2)) ↔
    ∀ c, ∃ p ∈ literals c, assignment p.1 = p.2 := by
  sorry

end LocalJoinsChallenge
