module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Range
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
@[expose] public noncomputable section

namespace DominantTaxa

/-- P a b c is the positive observation ab|c. Only observations on X are used. -/
abbrev Table := ℕ → ℕ → ℕ → Prop

def Dense (P : Table) (X : Finset ℕ) : Prop :=
  (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P a b c ↔ P b a c) ∧
  (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P a b c → a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c →
    P a b c ∨ P a c b ∨ P b c a

def SN (P : Table) (X C : Finset ℕ) : Prop :=
  C.Nonempty ∧ C ⊆ X ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ X \ C, ¬ P a z b

def Represents (P : Table) (X C : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ C ∧ ∀ x ∈ C, ∀ u ∈ X \ C, ∀ v ∈ X \ C,
    (P x u v → P r u v) ∧ (P u v x → P u v r)

def Good (P : Table) (X C : Finset ℕ) : Prop :=
  SN P X C ∧ ∃ r, Represents P X C r

def Child (P : Table) (X U C : Finset ℕ) : Prop :=
  Good P X C ∧ C ⊂ U ∧ ¬ ∃ D, Good P X D ∧ C ⊂ D ∧ D ⊂ U

noncomputable def Reps (P : Table) (X U : Finset ℕ) (r : Finset ℕ → ℕ) : Finset ℕ := by
  classical
  exact (U.powerset.filter (Child P X U)).image r

abbrev Arcs := Finset (ℕ × ℕ)

def parents (E : Arcs) (v : ℕ) := (E.filter (fun e => e.2 = v)).image Prod.fst
def kids (E : Arcs) (v : ℕ) := (E.filter (fun e => e.1 = v)).image Prod.snd

/-- Topologically numbered vertices and the bijection from X to the labelled leaves. -/
structure Network (X : Finset ℕ) where
  verts : Finset ℕ
  arcs : Arcs
  root : ℕ
  lab : ℕ → ℕ
  root_mem : root ∈ verts
  endpoints : ∀ e ∈ arcs, e.1 ∈ verts ∧ e.2 ∈ verts ∧ e.1 < e.2
  root_degree : (parents arcs root).card = 0 ∧ (kids arcs root).card = 2
  label_inj : Set.InjOn lab (X : Set ℕ)
  leaf_degree : ∀ x ∈ X, lab x ∈ verts ∧ (parents arcs (lab x)).card = 1 ∧ (kids arcs (lab x)).card = 0
  internal_degree : ∀ v ∈ verts, v ≠ root → v ∉ X.image lab →
    ((parents arcs v).card = 1 ∧ (kids arcs v).card = 2) ∨
    ((parents arcs v).card = 2 ∧ (kids arcs v).card = 1)

def reach (E : Arcs) := Relation.ReflTransGen (fun u v : ℕ => (u,v) ∈ E)

def connectedOn (E : Arcs) (B : Finset ℕ) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, Relation.ReflTransGen
    (fun a b : ℕ => a ∈ B ∧ b ∈ B ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)) u v

def capped {X : Finset ℕ} (N : Network X) (k : ℕ) : Prop :=
  ∀ B ⊆ N.verts, 3 ≤ B.card → connectedOn N.arcs B →
    (∀ v ∈ B, connectedOn N.arcs (B.erase v)) →
      (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

def switched {X : Finset ℕ} (N : Network X) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.verts, v ≠ N.root → (parents F v).card = 1

def displays {X : Finset ℕ} (N : Network X) (a b c : ℕ) : Prop :=
  ∃ F : Arcs, switched N F ∧ ∃ u ∈ N.verts,
    reach F u (N.lab a) ∧ reach F u (N.lab b) ∧ ¬ reach F u (N.lab c)

def feasible (k : ℕ) (P : Table) (X : Finset ℕ) : Prop :=
  X.card ≤ 1 ∨ ∃ N : Network X, capped N k ∧
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P a b c → displays N a b c

noncomputable def outgroups (P : Table) (X : Finset ℕ) : Finset ℕ := by
  classical
  exact X.filter (fun z => ∃ a ∈ X, ∃ b ∈ X, P a b z)

abbrev Nodes := Finset ℕ

def quotientSet (X C : Nodes) (c : ℕ) := insert c (X \ C)

inductive Width (P : Table) (w : ℕ) : Nodes → Prop where
  | leaf {X : Nodes} (n : X.card ≤ w) : Width P w X
  | split {X C : Nodes} {c : ℕ} (sn : SN P X C) (rep : Represents P X C c)
      (inside : Width P w C) (outside : Width P w (quotientSet X C c)) : Width P w X

end DominantTaxa

namespace DominantTaxaChallenge
open DominantTaxa

theorem factor_iff {P : Table} {X : Finset ℕ} {k : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C)) :
    feasible k P X ↔ ∀ U, Good P X U → 2 ≤ U.card → feasible k P (Reps P X U r) := by
  sorry

theorem small_obstruction {P : Table} {X : Finset ℕ} {k w : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w)
    (hno : ¬ feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬ feasible k P Y := by
  sorry

theorem unbounded_at_one (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Table) (X : Finset ℕ), X.card = n ∧ Dense P X ∧
      feasible 1 P X ∧ ¬ feasible 0 P X ∧
      ∀ C, SN P X C → C = X ∨ C.card = 1 := by
  sorry

theorem three_taxa {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) :
    feasible k P X ↔
      (outgroups P X).card ≤ k + 1 := by
  sorry

theorem factor_step {k x : ℕ} {P : Table} {X C : Nodes}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    feasible k P X ↔ feasible k P C ∧ feasible k P (quotientSet X C x) := by
  sorry

theorem recursive_obstruction {P : Table} {X : Nodes} {k w : ℕ}
    (h : Dense P X) (p : Width P w X) (n : ¬feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬feasible k P Y := by
  sorry

theorem greedy_width {P : Table} {X C : Nodes} {w x : ℕ}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    Width P w X ↔ Width P w C ∧ Width P w (quotientSet X C x) := by
  sorry

theorem static_width {P : Table} {X : Nodes} {w : ℕ} {r : Nodes → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w) :
    Width P w X := by
  sorry

theorem irreducible_width {P : Table} {X : Nodes} {w : ℕ}
    (t : ∀ C, SN P X C → C = X ∨ C.card = 1) (g : Width P w X) : X.card ≤ w := by
  sorry

theorem outgroup_bound {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) (h : feasible k P X) :
    (outgroups P X).card ≤ k+1 := by
  sorry

end DominantTaxaChallenge
