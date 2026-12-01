module
public import Mathlib
public section

namespace TripletDensity

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
abbrev Triplet := Taxa × Nat
abbrev Profile := Finset Triplet

def WellFormed (X : Taxa) (T : Profile) : Prop :=
  ∀ t ∈ T, t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

def restrict (T : Profile) (B : Taxa) : Profile := T.filter (fun t => t.1 ⊆ B)

def cooccur (T : Profile) (u v : Nat) : Prop :=
  u ≠ v ∧ ∃ t ∈ T, u ∈ t.1 ∧ v ∈ t.1

def connectedOn (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) a b

def uncut (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  S.Nonempty ∧ connectedOn E S ∧ ∀ x ∈ S, connectedOn E (S.erase x)

noncomputable def blocks (X : Taxa) (T : Profile) : Finset Taxa := by
  classical
  exact X.powerset.filter (fun B => uncut (cooccur T) B ∧
    ∀ C ⊆ X, B ⊆ C → uncut (cooccur T) C → B = C)

def holes (X : Taxa) (T : Profile) : Finset Taxa :=
  (X.powersetCard 3).filter (fun c => c ∉ T.image Prod.fst)

def Completion (X : Taxa) (T S : Profile) : Prop :=
  WellFormed X S ∧ T ⊆ S ∧
  (∀ c ∈ holes X T, ∃! x, (c,x) ∈ S) ∧
  ∀ t ∈ S, t ∈ T ∨ t.1 ∈ holes X T

noncomputable def completions (X : Taxa) (T : Profile) : Finset Profile := by
  classical
  exact ((X.powersetCard 3 ×ˢ X).powerset).filter (Completion X T)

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

def Feasible (k : Nat) (X : Taxa) (T : Profile) : Prop :=
  WellFormed X T ∧ ∃ N : Network, N.legal X ∧ N.levelAtMost k ∧
    ∀ t ∈ T, N.displays t

-- The last (largest) dummy on a cell is its outgroup in the scaffold.
def pad (X D : Taxa) (T : Profile) : Profile :=
  T ∪ (((X ∪ D).powersetCard 3 ×ˢ D).filter
    (fun t => t.2 ∈ t.1 ∧ ∀ y ∈ t.1 ∩ D, y ≤ t.2))

end TripletDensity

namespace TripletDensityChallenge
open TripletDensity

theorem feasible_restrict (k : Nat) (X B : Taxa) (T : Profile)
    (h : Feasible k X T) (hb : B ⊆ X) (hne : B.Nonempty) :
    Feasible k B (restrict T B) := by
  sorry

theorem glue (k : Nat) (X Y : Taxa) (T S : Profile) (hx : Feasible k X T)
    (hy : Feasible k Y S) (h : (X ∩ Y).card ≤ 1) :
    Feasible k (X ∪ Y) (T ∪ S) := by
  sorry

theorem block_factorization (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T, Feasible k B (restrict T B) := by
  sorry

theorem completion_count (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    (completions X T).card = 3^(holes X T).card := by
  sorry

theorem local_completion (k : Nat) (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    Feasible k X T ↔ ∃ S ∈ completions X T, Feasible k X S := by
  sorry

theorem solve_by_blocks (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T,
      ∃ S ∈ completions B (restrict T B), Feasible k B S := by
  sorry

theorem padding_iff (k : Nat) (X D : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) (hd : Disjoint X D) :
    Feasible k (X ∪ D) (pad X D T) ↔ Feasible k X T := by
  sorry

theorem padding_holes (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) : holes (X ∪ D) (pad X D T) = holes X T := by
  sorry

theorem padding_complete (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (hn : 3 ≤ X.card) (hne : D.Nonempty) :
    ∀ a ∈ X ∪ D, ∀ b ∈ X ∪ D, a ≠ b → cooccur (pad X D T) a b := by
  sorry

end TripletDensityChallenge
