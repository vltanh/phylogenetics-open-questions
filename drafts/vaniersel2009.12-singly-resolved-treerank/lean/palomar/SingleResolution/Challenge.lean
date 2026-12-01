module
public import Mathlib
public section

namespace SingleResolution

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

def Dense (X : Taxa) (T : Profile) : Prop :=
  WellFormed X T ∧ ∀ s ⊆ X, s.card = 3 → ∃ c ∈ s, (s,c) ∈ T

def Single (X : Taxa) (T : Profile) : Prop :=
  WellFormed X T ∧ ∀ s ⊆ X, s.card = 3 → ∃! c, (s,c) ∈ T

def Prime (X : Taxa) (T : Profile) : Prop :=
  ∀ C ⊆ X, SN T C → C.card ≤ 1 ∨ C = X

def LevelFit (X : Taxa) (T : Profile) (k : Nat) : Prop :=
  ∃ N, Fits N X T ∧ N.levelAtMost k

def RankFit (X : Taxa) (T : Profile) (k : Nat) : Prop :=
  ∃ N, Fits N X T ∧ Rank N ≤ k

def Reflects (N : Network) (X : Taxa) (T : Profile) : Prop :=
  N.legal X ∧ Reduced N ∧ ∀ s ⊆ X, s.card = 3 → ∀ c ∈ s, ((s,c) ∈ T ↔ N.displays (s,c))

def FreeEvents (T : Profile) (X : Taxa) (P : List (Nat × Nat)) : Prop :=
  (P.map Prod.fst).Nodup ∧ (∀ e ∈ P, e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2) ∧
  ∀ i : Fin P.length, ∀ j : Fin P.length, i < j →
    let e := P.get i
    let f := P.get j
    e.1 ≠ f.2 ∧ (e.2 ≠ f.1 → (({e.1,e.2,f.1} : Taxa),f.1) ∈ T)

noncomputable def Tables (X : Taxa) : Finset Profile := by
  classical
  exact (X.powerset.product X).powerset.filter (Single X)

noncomputable def WithFree (X : Taxa) (q : Nat) : Finset Profile := by
  classical
  exact (Tables X).filter (fun T => ∃ P, FreeEvents T X P ∧ P.length = q)

noncomputable def logarithmicSlack (n : Nat) : Nat :=
  ⌈4 * (Real.log (n : ℝ) / Real.log 3) + 5⌉₊

noncomputable def NearFull (n : Nat) : Finset Profile := by
  classical
  let X := Finset.range n
  exact (Tables X).filter (fun T => Prime X T ∧
    ∀ k, LevelFit X T k → n - logarithmicSlack n ≤ k)

end SingleResolution

namespace SingleResolutionChallenge
open SingleResolution

theorem singly_resolved_encoding (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hd : Dense X T) (hp : Prime X T) :
    ∃ Y R, Y.card ≤ 1200 * X.card ^ 5 ∧ Single Y R ∧
      (∀ k, LevelFit X T k ↔ LevelFit Y R k) ∧
      (∀ k, RankFit X T k ↔ RankFit Y R k) := by
  sorry

theorem singleton_reflection (X : Taxa) (T : Profile) (hn : X.Nonempty) (ht : Single X T) :
    (∃ N, Reflects N X T) ↔ ∃ a, a.valid ∧ a.labels = X ∧ Data a a = T := by
  sorry

theorem free_events_count (X : Taxa) (T : Profile) (N : Network) (ht : Single X T)
    (hn : Fits N X T) :
    ∃ P, FreeEvents T X P ∧ X.card ≤ P.length + Rank N + 1 := by
  sorry

theorem finite_event_probability (X : Taxa) (hn : 3 ≤ X.card) (q : Nat) (hq : 3 ≤ q) :
    ((WithFree X q).card : ℝ) *
      (3 : ℝ) ^ (q * (q-1) / 2 - q) ≤
    ((Tables X).card : ℝ) * (X.card : ℝ) ^ (2*q) := by
  sorry

theorem typical_minimum_level :
    Filter.Tendsto (fun n : Nat => ((NearFull n).card : ℝ) /
      ((Tables (Finset.range n)).card : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end SingleResolutionChallenge
