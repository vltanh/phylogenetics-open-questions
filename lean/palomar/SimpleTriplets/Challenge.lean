module
public import Mathlib
public section

namespace SimpleTriplets

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
abbrev Triplet := Taxa × Nat
abbrev Profile := Finset Triplet

def WellFormed (X : Taxa) (T : Profile) : Prop :=
  ∀ t ∈ T, t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

def restrict (T : Profile) (B : Taxa) : Profile := T.filter (fun t => t.1 ⊆ B)

def connectedOn (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) a b

def uncut (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  S.Nonempty ∧ connectedOn E S ∧ ∀ x ∈ S, connectedOn E (S.erase x)

structure Network where
  vertices : Taxa
  arcs : Arcs
  root : Nat
  leaf : Nat → Nat

def parents (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.2 = v)).image Prod.fst
def children (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.1 = v)).image Prod.snd

def Network.legal (N : Network) (X : Taxa) : Prop :=
  X.Nonempty ∧ N.root ∈ N.vertices ∧ X.image N.leaf ⊆ N.vertices ∧
  Set.InjOn N.leaf (X : Set Nat) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∃ r : Nat → Nat, ∀ e ∈ N.arcs, r e.1 < r e.2) ∧
  ∀ v ∈ N.vertices,
    let deg := ((parents N.arcs v).card, (children N.arcs v).card)
    if v = N.root then deg = (0, if X.card = 1 then 0 else 2) ∧
      (v ∈ X.image N.leaf ↔ X.card = 1)
    else if v ∈ X.image N.leaf then deg = (1,0)
    else deg = (1,2) ∨ deg = (2,1)

def Network.levelAtMost (N : Network) (k : Nat) : Prop :=
  ∀ B ⊆ N.vertices, 3 ≤ B.card →
    uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B →
    (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

def Network.switch (N : Network) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (parents F v).card = 1

def reachable (F : Arcs) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ F)

def Network.displays (N : Network) (t : Triplet) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices, ¬ reachable F v (N.leaf t.2) ∧
    ∀ x ∈ t.1, x ≠ t.2 → reachable F v (N.leaf x)

def Network.support (N : Network) (B : Taxa) : Prop :=
  uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B

def Network.blob (N : Network) (B : Taxa) : Prop :=
  B ⊆ N.vertices ∧ 3 ≤ B.card ∧ N.support B ∧
  ∀ C ⊆ N.vertices, B ⊆ C → N.support C → C = B

def Reduced (N : Network) : Prop :=
  ∀ B, N.blob B → 3 ≤ (N.arcs.filter (fun e => e.1 ∈ B ∧ e.2 ∉ B)).card

inductive Tree where
  | leaf : Nat → Tree
  | fork : Tree → Tree → Tree
deriving DecidableEq

def Tree.labels : Tree → Taxa
  | .leaf x => {x}
  | .fork a b => a.labels ∪ b.labels

def Tree.valid : Tree → Prop
  | .leaf _ => True
  | .fork a b => a.valid ∧ b.valid ∧ Disjoint a.labels b.labels

def Tree.clades : Tree → Finset Taxa
  | .leaf x => {{x}}
  | .fork a b => insert (a.labels ∪ b.labels) (a.clades ∪ b.clades)

def Data (a b : Tree) : Profile := by
  classical
  let X := a.labels
  exact (X.powerset.product X).filter (fun t => t.1.card = 3 ∧ t.2 ∈ t.1 ∧
    ∃ C ∈ a.clades ∪ b.clades, t.2 ∉ C ∧ t.1.erase t.2 ⊆ C)

def NoSharedCluster (a b : Tree) : Prop :=
  ∀ C ∈ a.clades ∩ b.clades, C.card ≤ 1 ∨ C = a.labels

def SN (T : Profile) (C : Taxa) : Prop :=
  ∀ t ∈ T, (t.1 ∩ C).card = 2 → t.2 ∉ C

def Rank (N : Network) : Nat := (N.vertices.filter (fun v => (parents N.arcs v).card = 2)).card

def Simple (N : Network) (X : Taxa) : Prop :=
  ∀ e ∈ N.arcs, e.2 ∈ X.image N.leaf ∨ connectedOn
    (fun u v => (u,v) ∈ N.arcs.erase e ∨ (v,u) ∈ N.arcs.erase e) N.vertices

def Fits (N : Network) (X : Taxa) (T : Profile) : Prop :=
  N.legal X ∧ Reduced N ∧ ∀ t ∈ T, N.displays t

def Shows (N : Network) (a : Tree) : Prop :=
  ∃ F, N.switch F ∧ ∀ C ∈ a.clades, ∃ v ∈ N.vertices,
    ∀ x ∈ a.labels, x ∈ C ↔ reachable F v (N.leaf x)

def HybridFeasible (a b : Tree) (k : Nat) : Prop :=
  ∃ N, N.legal a.labels ∧ Shows N a ∧ Shows N b ∧ Rank N ≤ k

def SimpleFeasible (X : Taxa) (T : Profile) (k : Nat) : Prop :=
  ∃ N, Fits N X T ∧ Simple N X ∧ Rank N ≤ k

def Opt (P : Nat → Prop) (h : Nat) : Prop := P h ∧ ∀ k, P k → h ≤ k

end SimpleTriplets

namespace SimpleTripletsChallenge
open SimpleTriplets

theorem common_clade_test (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (C : Taxa) (hc : C.Nonempty) (hs : C ⊆ a.labels) :
    SN (Data a b) C ↔ C ∈ a.clades ∩ b.clades := by
  sorry

theorem every_witness_simple (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 3 ≤ a.labels.card) (hp : NoSharedCluster a b)
    (N : Network) (hN : Fits N a.labels (Data a b)) : Simple N a.labels := by
  sorry

theorem bounded_overhead (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card)
    (h m : Nat) (hh : Opt (HybridFeasible a b) h) (hm : 1 ≤ m) :
    ∃ A B r, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ 3 ≤ A.labels.card ∧
      A.labels.card ≤ 2 + m * (a.labels.card - 1) ∧ NoSharedCluster A B ∧
      Opt (SimpleFeasible A.labels (Data A B)) r ∧ m*h ≤ r ∧ r ≤ m*h+1 := by
  sorry

theorem simultaneous_thresholds (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card) :
    ∃ A B, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ NoSharedCluster A B ∧
      3 ≤ A.labels.card ∧ A.labels.card ≤ 2 * a.labels.card ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (2*k+1) := by
  sorry

end SimpleTripletsChallenge
