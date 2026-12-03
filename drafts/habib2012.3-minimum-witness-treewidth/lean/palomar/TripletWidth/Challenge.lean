module
public import Mathlib
public section

namespace TripletWidth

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

def Network.edge (N : Network) (moral : Bool) (u v : Nat) : Prop :=
  u ≠ v ∧ ((u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs ∨
    (moral = true ∧ ∃ h, (u,h) ∈ N.arcs ∧ (v,h) ∈ N.arcs))

structure Bags where
  count : Nat
  bag : Nat → Taxa
  parent : Nat → Nat

def Bags.valid (D : Bags) (N : Network) (moral : Bool) (width : Nat) : Prop :=
  0 < D.count ∧ (∀ i < D.count, 0 < i → D.parent i < i) ∧
  (∀ i < D.count, D.bag i ⊆ N.vertices ∧ (D.bag i).card ≤ width + 1) ∧
  (∀ u ∈ N.vertices, ∃ i < D.count, u ∈ D.bag i) ∧
  (∀ u v, N.edge moral u v → ∃ i < D.count, u ∈ D.bag i ∧ v ∈ D.bag i) ∧
  ∀ v ∈ N.vertices, connectedOn
    (fun i j => (0 < i ∧ D.parent i = j) ∨ (0 < j ∧ D.parent j = i))
    ((Finset.range D.count).filter (fun i => v ∈ D.bag i))

def TreeBased (N : Network) (X : Taxa) : Prop :=
  ∃ F, N.switch F ∧ ∀ v ∈ N.vertices, ∃ x ∈ X, reachable F v (N.leaf x)

def Fits (N : Network) (X : Taxa) (T : Profile) : Prop :=
  N.legal X ∧ Reduced N ∧ ∀ t ∈ T, N.displays t

def TreeCompatible (X : Taxa) (T : Profile) : Prop :=
  ∃ N, Fits N X T ∧ ∀ v ∈ N.vertices, (parents N.arcs v).card ≤ 1

def Attains (X : Taxa) (T : Profile) (moral wantBase : Bool) (k : Nat) : Prop :=
  ∃ N D, Fits N X T ∧ (wantBase = true → TreeBased N X) ∧ D.valid N moral k

def Full (X : Taxa) (T : Profile) : Prop :=
  ∀ t, t ∈ T ↔ t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

end TripletWidth

namespace TripletWidthChallenge
open TripletWidth

theorem width_dichotomy (X : Taxa) (T : Profile) (moral base : Bool)
    (hx : 2 ≤ X.card) (ht : WellFormed X T) (k : Nat) :
    Attains X T moral base k ↔ 2 ≤ k ∨ (1 ≤ k ∧ TreeCompatible X T) := by
  sorry

theorem universal_widths (X : Taxa) (T : Profile) (hx : 3 ≤ X.card) (ht : Full X T) :
    ∃ N D P, Fits N X T ∧ TreeBased N X ∧ D.valid N true 2 ∧ P.valid N true 3 ∧
      (∀ i < P.count, 0 < i → P.parent i = i - 1) ∧
      N.vertices.card = 4 * X.card - 3 ∧ N.arcs.card = 5 * (X.card - 1) ∧
      N.levelAtMost (X.card - 1) := by
  sorry

theorem full_rank_separation (X : Taxa) (T : Profile) (hx : 3 ≤ X.card) (ht : Full X T)
    (N : Network) (hn : Fits N X T) (k : Nat) (hk : N.levelAtMost k) :
    X.card - 1 ≤ k := by
  sorry

end TripletWidthChallenge
