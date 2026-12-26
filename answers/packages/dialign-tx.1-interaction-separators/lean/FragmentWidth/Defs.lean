import Mathlib

namespace FragmentWidth

noncomputable section

abbrev Residue := ℕ × ℕ

structure Fragment where
  left : ℕ
  right : ℕ
  beginLeft : ℕ
  beginRight : ℕ
  length : ℕ
  weight : ℝ

def Fragment.pairAt (f : Fragment) (i : ℕ) : Residue × Residue :=
  ((f.left, f.beginLeft + i), (f.right, f.beginRight + i))

def Fragment.overlaps (f g : Fragment) : Prop :=
  f.left = g.left ∧ f.right = g.right ∧
    (max f.beginLeft g.beginLeft < min (f.beginLeft + f.length) (g.beginLeft + g.length) ∨
     max f.beginRight g.beginRight < min (f.beginRight + f.length) (g.beginRight + g.length))

structure Library (n : ℕ) where
  rows : ℕ
  rowLength : ℕ → ℕ
  fragments : Fin n → Fragment

def Library.valid {n : ℕ} (F : Library n) : Prop :=
  ∀ f : Fin n, let x := F.fragments f
    x.left < x.right ∧ x.right < F.rows ∧ 0 < x.length ∧
      x.beginLeft + x.length ≤ F.rowLength x.left ∧
      x.beginRight + x.length ≤ F.rowLength x.right

def Library.active {n : ℕ} (F : Library n) : Finset Residue :=
  Finset.univ.biUnion fun f : Fin n =>
    (Finset.range (F.fragments f).length).biUnion fun i =>
      let p := (F.fragments f).pairAt i
      {p.1, p.2}

def Library.score {n : ℕ} (F : Library n) (chosen : Finset (Fin n)) : ℝ :=
  ∑ f ∈ chosen, (F.fragments f).weight

def Library.consistent {n : ℕ} (F : Library n) (chosen : Finset (Fin n)) : Prop :=
  (∀ f ∈ chosen, ∀ g ∈ chosen, f ≠ g → ¬ (F.fragments f).overlaps (F.fragments g)) ∧
  ∃ rank : Residue → ℕ,
    (∀ row < F.rows, ∀ x < F.rowLength row, ∀ y < F.rowLength row,
      x < y → rank (row, x) < rank (row, y)) ∧
    ∀ f ∈ chosen, ∀ i < (F.fragments f).length,
      let p := (F.fragments f).pairAt i
      rank p.1 = rank p.2

inductive Vertex (n : ℕ) where
  | residue (x : Residue)
  | flag (f : Fin n)
  deriving DecidableEq

inductive Constraint (n : ℕ) where
  | rowOrder (x y : Residue)
  | selectedPair (f : Fin n) (x y : Residue)
  | overlap (f g : Fin n)
  deriving DecidableEq

def Constraint.scope {n : ℕ} : Constraint n → Finset (Vertex n)
  | .rowOrder x y => {.residue x, .residue y}
  | .selectedPair f x y => {.flag f, .residue x, .residue y}
  | .overlap f g => {.flag f, .flag g}

structure State (n : ℕ) where
  rank : Residue → ℕ
  chosen : Fin n → Bool

def Constraint.holds {n : ℕ} (state : State n) : Constraint n → Prop
  | .rowOrder x y => state.rank x < state.rank y
  | .selectedPair f x y => state.chosen f = true → state.rank x = state.rank y
  | .overlap f g => state.chosen f = true → state.chosen g = false

def Library.consecutive {n : ℕ} (F : Library n) (x y : Residue) : Prop :=
  x ∈ F.active ∧ y ∈ F.active ∧ x.1 = y.1 ∧ x.2 < y.2 ∧
    ∀ z ∈ F.active, z.1 = x.1 → ¬ (x.2 < z.2 ∧ z.2 < y.2)

def Library.constraints {n : ℕ} (F : Library n) : Finset (Constraint n) := by
  classical
  exact (F.active.biUnion fun x =>
      (F.active.filter (F.consecutive x)).image (.rowOrder x)) ∪
    (Finset.univ.biUnion fun f : Fin n =>
      (Finset.range (F.fragments f).length).image fun i =>
        let p := (F.fragments f).pairAt i
        .selectedPair f p.1 p.2) ∪
    (Finset.univ.biUnion fun f : Fin n =>
      (Finset.univ.filter fun g : Fin n =>
        f < g ∧ (F.fragments f).overlaps (F.fragments g)).image (.overlap f))

def Library.vertices {n : ℕ} (F : Library n) : Finset (Vertex n) :=
  (F.active.image Vertex.residue) ∪ (Finset.univ.image Vertex.flag)

def Library.accepts {n : ℕ} (F : Library n) (state : State n) : Prop :=
  ∀ c ∈ F.constraints, c.holds state

def agrees {n : ℕ} (X : Finset (Vertex n)) (s t : State n) : Prop :=
  (∀ x y : Residue, .residue x ∈ X → .residue y ∈ X →
    (s.rank x ≤ s.rank y ↔ t.rank x ≤ t.rank y)) ∧
  (∀ f : Fin n, .flag f ∈ X → s.chosen f = t.chosen f)

structure Decomposition (n : ℕ) where
  nodeCount : ℕ
  parent : ℕ → ℕ
  bag : ℕ → Finset (Vertex n)

def Decomposition.ancestor {n : ℕ} (T : Decomposition n) (a b : ℕ) : Prop :=
  ∃ k : ℕ, (T.parent^[k]) b = a

def Decomposition.running {n : ℕ} (T : Decomposition n) (v : Vertex n) : Prop :=
  ∃ top < T.nodeCount, v ∈ T.bag top ∧
    ∀ i < T.nodeCount, v ∈ T.bag i →
      T.ancestor top i ∧
      ∀ j < T.nodeCount, T.ancestor top j → T.ancestor j i → v ∈ T.bag j

def Decomposition.valid {n : ℕ} (T : Decomposition n) (F : Library n) : Prop :=
  0 < T.nodeCount ∧ T.parent 0 = 0 ∧
    (∀ i < T.nodeCount, 0 < i → T.parent i < i) ∧
    (∀ i < T.nodeCount, T.bag i ⊆ F.vertices) ∧
    (∀ v ∈ F.vertices, T.running v) ∧
    (∀ c ∈ F.constraints, ∃ i < T.nodeCount, c.scope ⊆ T.bag i)

def shifted (shifts : ℕ → ℤ) (x : Residue) : ℤ :=
  (x.2 : ℤ) + shifts x.1

def banded {n : ℕ} (F : Library n) (shifts : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ f : Fin n, ∀ i < (F.fragments f).length,
    let p := (F.fragments f).pairAt i
    |shifted shifts p.1 - shifted shifts p.2| ≤ (d : ℤ)

def nextPosition {n : ℕ} (F : Library n) (x : Residue) : ℕ :=
  let after := (F.active.filter fun y => y.1 = x.1 ∧ x.2 < y.2).image Prod.snd
  ((after.toList.mergeSort fun a b => decide (a ≤ b)).head?).getD x.2

def bandInterval {n : ℕ} (F : Library n) (shifts : ℕ → ℤ) (d : ℕ) :
    Vertex n → ℤ × ℤ
  | .residue x =>
    (shifted shifts x, max (shifted shifts x + d) (shifted shifts (x.1, nextPosition F x)))
  | .flag i =>
    let f := F.fragments i
    let a := shifted shifts (f.left, f.beginLeft)
    let b := shifted shifts (f.right, f.beginRight)
    (min a b, max a b + (f.length : ℤ) - 1)

def bandBag {n : ℕ} (F : Library n) (shifts : ℕ → ℤ) (d : ℕ) (t : ℤ) :
    Finset (Vertex n) :=
  F.vertices.filter fun v =>
    let p := bandInterval F shifts d v
    p.1 ≤ t ∧ t ≤ p.2

def bandEndpoints {n : ℕ} (F : Library n) (shifts : ℕ → ℤ) (d : ℕ) : Finset ℤ :=
  F.vertices.biUnion fun v =>
    let p := bandInterval F shifts d v
    {p.1, p.2}

def Vertex.isFlag {n : ℕ} : Vertex n → Bool
  | .flag _ => true
  | .residue _ => false

def witness : Library 5 where
  rows := 4
  rowLength := fun _ => 2
  fragments := ![⟨0, 1, 0, 1, 1, 3⟩, ⟨1, 2, 0, 1, 1, 2⟩, ⟨0, 2, 1, 0, 1, 2⟩,
    ⟨1, 3, 0, 1, 1, 2⟩, ⟨0, 3, 1, 0, 1, 2⟩]

def greedy {n : ℕ} (F : Library n) (order : List (Fin n)) : Finset (Fin n) := by
  classical
  exact order.foldl (fun s i => if F.consistent (insert i s) then insert i s else s) ∅

end

end FragmentWidth
