module

public import ColumnNormalization.Defs

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

/-- Finite-time pure-insertion branch data. No reversibility or stationary-letter condition. -/
structure InsertionBranch (α : Type*) where
  xi : ℝ
  transition : α → α → ℝ
  inserted : α → ℝ

def BranchValid {α : Type*} [Fintype α] (e : InsertionBranch α) : Prop :=
  (0 ≤ e.xi ∧ e.xi < 1) ∧
  (∀ i j, 0 ≤ e.transition i j) ∧ (∀ i, ∑ j, e.transition i j = 1) ∧
  (∀ j, 0 ≤ e.inserted j) ∧ (∑ j, e.inserted j) = 1

inductive InsertionTree (α : Type*)
  | leaf
  | fork (e f : InsertionBranch α) (left right : InsertionTree α)

def TreeValid {α : Type*} [Fintype α] : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r => BranchValid e ∧ BranchValid f ∧ TreeValid l ∧ TreeValid r

def TreeColumn {α : Type*} : InsertionTree α → Type _
  | .leaf => Option α
  | .fork _ _ l r => TreeColumn l × TreeColumn r

instance treeColumnFintype {α : Type*} [Fintype α] :
    (t : InsertionTree α) → Fintype (TreeColumn t)
  | .leaf => (show Fintype (Option α) from inferInstance)
  | .fork _ _ l r => @instFintypeProd _ _ (treeColumnFintype l) (treeColumnFintype r)

def treeGap {α : Type*} : (t : InsertionTree α) → TreeColumn t
  | .leaf => none
  | .fork _ _ l r => (treeGap l, treeGap r)

def inheritedColumn {α : Type*} [Fintype α] :
    (t : InsertionTree α) → α → TreeColumn t → ℝ
  | .leaf, i, u => if u = some i then 1 else 0
  | .fork e f l r, i, (u, v) =>
      ((1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u) *
      ((1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j v)

/-- One insertion origin, with a gap in the other child. In the deletion-free submodel
all-gap contributions vanish, so this is also the source's clamped recursion. -/
def bornColumn {α : Type*} [Fintype α] :
    (t : InsertionTree α) → TreeColumn t → ℝ
  | .leaf, _ => 0
  | .fork e f l r, (u, v) =>
      (e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u) *
        (if v = treeGap r then 1 else 0) +
      (if u = treeGap l then 1 else 0) *
        (f.xi * (∑ j, f.inserted j * inheritedColumn r j v) + bornColumn r v)

def treeColumnWeight {α : Type*} [Fintype α] (p : ℝ) (pi : α → ℝ)
    (t : InsertionTree α) (u : TreeColumn t) : ℝ :=
  p * (∑ i, pi i * inheritedColumn t i u) + bornColumn t u

def ancestralMass {α : Type*} : InsertionTree α → ℝ
  | .leaf => 1
  | .fork e f l r => ((1 - e.xi) * ancestralMass l) * ((1 - f.xi) * ancestralMass r)

def insertionMass {α : Type*} : InsertionTree α → ℝ
  | .leaf => 0
  | .fork e f l r => e.xi * ancestralMass l + insertionMass l +
      f.xi * ancestralMass r + insertionMass r

def totalDefect {α : Type*} : InsertionTree α → ℝ
  | .leaf => 0
  | .fork e f l r => totalDefect l + totalDefect r +
      (1 - (1 - e.xi) * ancestralMass l) * (1 - (1 - f.xi) * ancestralMass r)

def inactiveTree {α : Type*} : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r => (e.xi = 0 ∧ inactiveTree l) ∧ (f.xi = 0 ∧ inactiveTree r)

/-- All positive insertion parameters can lie on one chosen root-to-leaf path. -/
def singleLineage {α : Type*} : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r =>
      ((e.xi = 0 ∧ inactiveTree l) ∧ singleLineage r) ∨
      ((f.xi = 0 ∧ inactiveTree r) ∧ singleLineage l)

def terminalMass {α : Type*} (p : ℝ) (t : InsertionTree α) : ℝ :=
  (1 - p) * ancestralMass t

def scalarBranch (x : ℝ) : InsertionBranch Unit :=
  ⟨x, fun _ _ => 1, fun _ => 1⟩

def twoTipTree (x y : ℝ) : InsertionTree Unit :=
  .fork (scalarBranch x) (scalarBranch y) .leaf .leaf

end ColumnNormalization
