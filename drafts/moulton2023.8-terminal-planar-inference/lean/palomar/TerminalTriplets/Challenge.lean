module
public import Mathlib
public section

namespace TerminalTriplets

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

def Ordered (X : Taxa) (p : Nat → Nat) : Prop := Set.InjOn p (X : Set Nat)

def Outer (p : Nat → Nat) (t : Triplet) : Prop :=
  (∀ x ∈ t.1, p t.2 ≤ p x) ∨ (∀ x ∈ t.1, p x ≤ p t.2)

def Interval (X C : Taxa) (p : Nat → Nat) : Prop :=
  C ⊆ X ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ X, p a ≤ p c → p c ≤ p b → c ∈ C

def FullTree (X : Taxa) (C : Finset Taxa) : Prop :=
  X ∈ C ∧ (∀ x ∈ X, {x} ∈ C) ∧ (∀ A ∈ C, A.Nonempty ∧ A ⊆ X) ∧
  (∀ A ∈ C, ∀ B ∈ C, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧ C.card = 2 * X.card - 1

def ShowsTree (N : Network) (X : Taxa) (C : Finset Taxa) : Prop :=
  ∃ F, N.switch F ∧ ∀ B ∈ C, ∃ v ∈ N.vertices,
    ∀ x ∈ X, x ∈ B ↔ reachable F v (N.leaf x)

noncomputable def captured (T : Profile) (w : Triplet → Nat) (P : Triplet → Prop) : Nat := by
  classical
  exact ∑ t ∈ T.filter P, w t

end TerminalTriplets

namespace TerminalTripletsChallenge
open TerminalTriplets

theorem one_universal_for_order (X : Taxa) (p : Nat → Nat) (hn : X.Nonempty)
    (ho : Ordered X p) :
    ∃ N, N.legal X ∧ Terminal N X ∧ N.vertices.card ≤ 2 * X.card * X.card ∧
      ∀ C, FullTree X C → (ShowsTree N X C ↔ ∀ A ∈ C, Interval X A p) := by
  sorry

theorem compatible_triplets (X : Taxa) (T : Profile) (hn : X.Nonempty)
    (h : WellFormed X T) :
    (∃ N, N.legal X ∧ Terminal N X ∧ ∀ t ∈ T, N.displays t) ↔
      ∃ p, Ordered X p ∧ ∀ t ∈ T, Outer p t := by
  sorry

theorem complete_tree_input (X : Taxa) (S : Finset (Finset Taxa)) (hn : X.Nonempty)
    (h : ∀ C ∈ S, FullTree X C) :
    (∃ N, N.legal X ∧ Terminal N X ∧ ∀ C ∈ S, ShowsTree N X C) ↔
      ∃ p, Ordered X p ∧ ∀ C ∈ S, ∀ A ∈ C, Interval X A p := by
  sorry

theorem best_weight (X : Taxa) (T : Profile) (w : Triplet → Nat)
    (hn : X.Nonempty) (h : WellFormed X T) (k : Nat) :
    (∃ N, N.legal X ∧ Terminal N X ∧ k ≤ captured T w N.displays) ↔
      ∃ p, Ordered X p ∧ k ≤ captured T w (Outer p) := by
  sorry

end TerminalTripletsChallenge
