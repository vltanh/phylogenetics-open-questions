module
public import Mathlib
public section

namespace WeightedNetworks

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

noncomputable def triplets (X : Taxa) : Profile := by
  classical
  exact (X.powersetCard 3).biUnion (fun q => q.image (fun x => (q,x)))

abbrev Weight := Triplet → Int

noncomputable def score (X : Taxa) (w : Weight) (N : Network) : Int := by
  classical
  exact ∑ t ∈ triplets X, if N.displays t then w t else 0

def feasible (X : Taxa) (k : Nat) (N : Network) : Prop :=
  N.legal X ∧ N.levelAtMost k ∧ Reduced N

def optimal (X : Taxa) (k : Nat) (w : Weight) (N : Network) : Prop :=
  feasible X k N ∧ ∀ M, feasible X k M → score X w M ≤ score X w N

def fits (N : Network) (P Q : Profile) : Prop :=
  (∀ t ∈ P, N.displays t) ∧ (∀ t ∈ Q, ¬ N.displays t)

noncomputable def bonus (X : Taxa) (w : Weight) : Int :=
  1 + 2 * ∑ t ∈ triplets X, |w t|

noncomputable def boosted (X : Taxa) (P Q : Profile) (w : Weight) : Weight :=
  fun t => w t + (if t ∈ P then bonus X w else 0) - (if t ∈ Q then bonus X w else 0)

noncomputable def box (w : Weight) (A B C : Taxa) : Int := by
  classical
  exact ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
    if a < b ∧ a ≠ c ∧ b ≠ c then w (({a,b,c} : Taxa),c) else 0

def blocks (X : Taxa) (D : Fin 3 → Taxa) : Prop :=
  (∀ i, D i ⊆ X) ∧ (∀ x ∈ X, ∃! i, x ∈ D i)

-- A straight-line max-plus circuit has static addresses. It works on all
-- signed weight vectors over the same taxon set.
inductive Gate where
  | zero
  | input (t : Triplet)
  | plus (a b : Nat)
  | larger (a b : Nat)

def Gate.run (w : Weight) (old : Array Int) : Gate → Int
  | .zero => 0
  | .input t => w t
  | .plus a b => old[a]?.getD 0 + old[b]?.getD 0
  | .larger a b => max (old[a]?.getD 0) (old[b]?.getD 0)

def Gate.valid (X : Taxa) (i : Nat) : Gate → Prop
  | .zero => True
  | .input t => t ∈ triplets X
  | .plus a b | .larger a b => a < i ∧ b < i

abbrev Circuit := List Gate

def circuitValue (c : Circuit) (w : Weight) : Int :=
  ((c.foldl (fun old gate => old.push (gate.run w old)) (#[] : Array Int)).back?).getD 0

def computes (X : Taxa) (k : Nat) (c : Circuit) : Prop :=
  (∀ i : Fin c.length, (c.get i).valid X i.val) ∧
  ∀ w, ∃ N, optimal X k w N ∧ circuitValue c w = score X w N

end WeightedNetworks

namespace WeightedNetworksChallenge
open WeightedNetworks

theorem rect_partition (X A B C : Taxa) (D : Fin 3 → Taxa) (w : Weight)
    (hd : blocks X D) (ha : A ⊆ X) (hb : B ⊆ X) (hc : C ⊆ X) :
    box w A B C = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      box w (A ∩ D i) (B ∩ D j) (C ∩ D k) := by
  sorry

theorem tree_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 3 ^ X.card ∧ computes X 0 A := by
  sorry

theorem level_one_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 4 ^ X.card ∧ computes X 1 A := by
  sorry

theorem fixed_level_circuit :
    ∃ f : Nat → Nat, ∀ k : Nat, 2 ≤ k → ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ f k * (5*k+1) ^ X.card ∧ computes X k A := by
  sorry

theorem level_two_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 11 ^ X.card ∧ computes X 2 A := by
  sorry

theorem signed_constraints (X : Taxa) (P Q : Profile) (k : Nat) (w : Weight) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q) (hopt : optimal X k (boosted X P Q w) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → score X w M ≤ score X w N := by
  sorry

end WeightedNetworksChallenge
