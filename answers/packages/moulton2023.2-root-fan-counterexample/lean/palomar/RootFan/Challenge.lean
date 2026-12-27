module
public import Mathlib
public section

namespace RootFan

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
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

def rel (N : Network) (u v : Nat) : Prop := (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs

def HasMinor (G : Nat → Nat → Prop) (V : Taxa) (n : Nat) (H : Nat → Nat → Prop) : Prop :=
  ∃ branch : Nat → Taxa,
    (∀ i < n, (branch i).Nonempty ∧ branch i ⊆ V ∧ connectedOn G (branch i)) ∧
    (∀ i < n, ∀ j < n, i ≠ j → Disjoint (branch i) (branch j)) ∧
    ∀ i < n, ∀ j < n, H i j → ∃ u ∈ branch i, ∃ v ∈ branch j, G u v

def Planar (G : Nat → Nat → Prop) (V : Taxa) : Prop :=
  ¬ HasMinor G V 5 (fun i j => i ≠ j) ∧
  ¬ HasMinor G V 6 (fun i j => (i < 3 ∧ 3 ≤ j) ∨ (j < 3 ∧ 3 ≤ i))

def Terminal (N : Network) (X : Taxa) : Prop :=
  ∃ z ∉ N.vertices, let A := insert N.root (X.image N.leaf)
                    Planar (fun u v => rel N u v ∨ (u = z ∧ v ∈ A) ∨ (v = z ∧ u ∈ A))
                      (insert z N.vertices)

def FanPlanar (N : Network) (X : Taxa) : Prop :=
  Planar (fun u v => rel N u v ∨
      (u = N.root ∧ v ∈ X.image N.leaf) ∨ (v = N.root ∧ u ∈ X.image N.leaf)) N.vertices

def TreeChild (N : Network) : Prop :=
  ∀ v ∈ N.vertices, (children N.arcs v).Nonempty →
    ∃ w ∈ children N.arcs v, (parents N.arcs w).card = 1

def Normal (N : Network) : Prop :=
  TreeChild N ∧ ∀ e ∈ N.arcs, ¬ reachable (N.arcs.erase e) e.1 e.2

def Temporal (N : Network) : Prop :=
  ∃ t : Nat → Nat, ∀ e ∈ N.arcs,
    if (parents N.arcs e.2).card ≥ 2 then t e.1 = t e.2 else t e.1 < t e.2

def BaseTree (N : Network) (X : Taxa) : Prop :=
  ∃ F, N.switch F ∧ ∀ v ∈ N.vertices, ∃ x ∈ X, reachable F v (N.leaf x)

def Bad (N : Network) (X : Taxa) : Prop :=
  N.legal X ∧ Planar (rel N) N.vertices ∧ FanPlanar N X ∧ ¬ Terminal N X

end RootFan

namespace RootFanChallenge
open RootFan

theorem rooted_fan_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 2 ∧ Bad N X ∧ BaseTree N X ∧ N.levelAtMost 2 := by
  sorry

theorem tree_child_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 3 ∧ Bad N X ∧ TreeChild N ∧ N.levelAtMost 2 := by
  sorry

theorem temporal_normal_counterexample :
    ∃ (N : Network) (X : Taxa), X.card = 5 ∧ Bad N X ∧ Normal N ∧ Temporal N ∧
      N.levelAtMost 2 := by
  sorry

theorem one_taxon_converse (N : Network) (X : Taxa) (hr : N.root ∈ N.vertices)
    (hl : X.image N.leaf ⊆ N.vertices) (hn : X.card = 1)
    (hf : FanPlanar N X) : Terminal N X := by
  sorry

end RootFanChallenge
