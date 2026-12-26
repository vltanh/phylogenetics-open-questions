module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BinaryStack

abbrev Vertex (m : ℕ) := Fin m
abbrev Arcs (m : ℕ) := Finset (Vertex m × Vertex m)
abbrev Profile (n : ℕ) := Fin n → ℕ

structure Network (n m : ℕ) where
  root : Vertex m
  leaf : Fin n ↪ Vertex m
  arcs : Arcs m

def inNeighbors {m : ℕ} (arcs : Arcs m) (v : Vertex m) :=
  Finset.univ.filter fun w => (w, v) ∈ arcs

def outNeighbors {m : ℕ} (arcs : Arcs m) (v : Vertex m) :=
  Finset.univ.filter fun w => (v, w) ∈ arcs

def Network.indeg {n m : ℕ} (N : Network n m) (u : Vertex m) :=
  (inNeighbors N.arcs u).card

def Network.outdeg {n m : ℕ} (N : Network n m) (u : Vertex m) :=
  (outNeighbors N.arcs u).card

def Network.valid {n m : ℕ} (N : Network n m) : Prop :=
  (∀ v, ¬Relation.TransGen (fun a b => (a, b) ∈ N.arcs) v v) ∧
  N.indeg N.root = 0 ∧
  ((n = 1 ∧ m = 1) ∨ N.outdeg N.root = 2) ∧
  (∀ v, N.outdeg v = 0 ↔ ∃ x, N.leaf x = v) ∧
  ∀ v, v ≠ N.root →
    (N.indeg v = 1 ∧ (N.outdeg v = 0 ∨ N.outdeg v = 2)) ∨
      (2 ≤ N.indeg v ∧ N.outdeg v = 1)

def Network.binary {n m : ℕ} (N : Network n m) : Prop := ∀ v, N.indeg v ≤ 2

def Network.branching {n m : ℕ} (N : Network n m) (v : Vertex m) : Prop :=
  N.outdeg v = 2 ∧ N.indeg v ≤ 1

def Network.reticulating {n m : ℕ} (N : Network n m) (v : Vertex m) : Prop :=
  2 ≤ N.indeg v

/-- The vertices with in-degree at least two. -/
def Network.reticulationCount {n m : ℕ} (N : Network n m) : ℕ :=
  (Finset.univ.filter fun v => 2 ≤ N.indeg v).card

def Network.stackStep {n m : ℕ} (N : Network n m) (u v : Vertex m) : Prop :=
  (u, v) ∈ N.arcs ∧ N.reticulating u ∧ N.reticulating v

def Network.stackFree {n m : ℕ} (N : Network n m) : Prop := ∀ u v, ¬N.stackStep u v

def Network.paths {n m : ℕ} (N : Network n m) (v : Vertex m) (x : Fin n) : ℕ :=
  let A : Matrix (Vertex m) (Vertex m) ℕ := fun a b => if (a, b) ∈ N.arcs then 1 else 0
  ∑ k ∈ Finset.range m, (A ^ k) v (N.leaf x)

def Network.profile {n m : ℕ} (N : Network n m) : Multiset (Profile n) :=
  (Finset.univ : Finset (Vertex m)).val.map N.paths

def Network.augmented {n m : ℕ} (N : Network n m) : Multiset (Profile n × ℕ) :=
  (Finset.univ : Finset (Vertex m)).val.map fun v => (N.paths v, N.indeg v)

def Isom {n m m' : ℕ} (N : Network n m) (M : Network n m') : Prop :=
  ∃ e : Vertex m ≃ Vertex m',
    (∀ v w, (v, w) ∈ N.arcs ↔ (e v, e w) ∈ M.arcs) ∧
    ∀ x, e (N.leaf x) = M.leaf x

structure State (m : ℕ) where
  live : Finset (Vertex m)
  root : Vertex m
  arcs : Arcs m

def State.remove {m : ℕ} (s : State m) (v : Vertex m) : State m :=
  ⟨s.live.erase v, s.root, s.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v⟩

def State.suppress {m : ℕ} (s : State m) (v : Vertex m) : State m :=
  {(s.remove v) with
    arcs := (s.remove v).arcs ∪ (inNeighbors s.arcs v ×ˢ outNeighbors s.arcs v)}

def State.reduce {m : ℕ} (s : State m) (a b p : Vertex m) : State m :=
  if p = s.root then {((s.remove b).remove p) with root := a}
  else (s.remove b).suppress p

def State.cut {m : ℕ} (s : State m) (pa pb : Vertex m) : State m :=
  let s₁ : State m := {s with arcs := s.arcs.erase (pa, pb)}
  let s₂ := s₁.suppress pa
  if (inNeighbors s.arcs pb).card = 2 then s₂.suppress pb else s₂

def State.step {m : ℕ} (s s' : State m) : Prop :=
  ∃ a b pa pb : Vertex m,
    a ∈ s.live ∧ b ∈ s.live ∧ a ≠ b ∧
    (outNeighbors s.arcs a).card = 0 ∧ (outNeighbors s.arcs b).card = 0 ∧
    inNeighbors s.arcs a = {pa} ∧ inNeighbors s.arcs b = {pb} ∧
    ((pa = pb ∧ s' = s.reduce a b pa) ∨
      ((pa, pb) ∈ s.arcs ∧ 2 ≤ (inNeighbors s.arcs pb).card ∧ s' = s.cut pa pb))

def Network.orchard {n m : ℕ} (N : Network n m) : Prop :=
  ∃ s : State m, Relation.ReflTransGen State.step ⟨Finset.univ, N.root, N.arcs⟩ s ∧
    s.live.card = 1

def Network.sameClass {n m : ℕ} (N : Network n m) (u v : Vertex m) : Prop :=
  Relation.EqvGen N.stackStep u v

noncomputable def Network.representatives {n m : ℕ} (N : Network n m) : Finset (Vertex m) := by
  classical
  exact Finset.univ.filter fun u => ∀ v, N.sameClass u v → u ≤ v

abbrev Rep {n m : ℕ} (N : Network n m) := {u : Vertex m // u ∈ N.representatives}

noncomputable def Network.collapseCount {n m : ℕ} (N : Network n m)
    (u v : Rep N) : ℕ := by
  classical
  exact if u = v then 0 else
    (N.arcs.filter fun e => N.sameClass u e.1 ∧ N.sameClass v e.2).card

def CollapseMatches {n m m' : ℕ} (N : Network n m) (C : Network n m') : Prop :=
  ∃ e : Rep N ≃ Vertex m',
    (∀ u v, N.collapseCount u v = if (e u, e v) ∈ C.arcs then 1 else 0) ∧
    ∀ x, ∃ u : Rep N, N.sameClass u (N.leaf x) ∧ e u = C.leaf x

def CollapseIso {n m m' : ℕ} (N : Network n m) (M : Network n m') : Prop :=
  ∃ e : Rep N ≃ Rep M,
    (∀ u v, N.collapseCount u v = M.collapseCount (e u) (e v)) ∧
    ∀ x, ∃ u : Rep N, N.sameClass u (N.leaf x) ∧ M.sameClass (e u) (M.leaf x)

noncomputable def predicted {n : ℕ} (P : Multiset (Profile n)) : Multiset (Profile n × ℕ) := by
  classical
  exact P.toFinset.val.bind fun q =>
    if 1 < P.count q then { (q, 1), (q, P.count q) }
    else if (∀ r ∈ P, r ≠ q → (∑ i, r i) < (∑ i, q i)) then {(q, 0)}
    else {(q, 1)}

/-- Theorem 1 of Reichling–van Iersel–Murakami (2026), in this network convention. -/
def ReichlingEncoding : Prop :=
  ∀ {n m m' : ℕ} (N : Network n m) (M : Network n m'),
    N.valid → M.valid → N.stackFree → M.stackFree → N.orchard →
    N.augmented = M.augmented → Isom N M

end BinaryStack

namespace BinaryStackChallenge

open BinaryStack
open scoped BigOperators

/-- A binary network with `m` vertices and `n` leaves has `(m + 1 - 2*n)/2` reticulations. -/
theorem binary_degree_count {n m : ℕ} (N : Network n m) (hN : N.valid)
    (hB : N.binary) : 2 * N.reticulationCount + 2 * n = m + 1 := by
  sorry

/-- Equal full profiles of valid binary networks force equal reticulation counts. -/
theorem equal_reticulation_counts {n m m' : ℕ} (N : Network n m) (M : Network n m')
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (hP : N.profile = M.profile) : N.reticulationCount = M.reticulationCount := by
  sorry

/-- The published augmented-profile encoding gives the isomorphism once the collapses are verified. -/
theorem collapse_iso_of_augmented {n m m' c c' : ℕ}
    (N : Network n m) (M : Network n m') (C : Network n c) (D : Network n c')
    (hC : CollapseMatches N C) (hD : CollapseMatches M D)
    (vC : C.valid) (vD : D.valid) (sC : C.stackFree) (sD : D.stackFree)
    (oC : C.orchard) (hP : C.augmented = D.augmented) (rim : ReichlingEncoding) :
    CollapseIso N M := by
  sorry

end BinaryStackChallenge
