module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

abbrev Block (α : Type*) := Finset α
abbrev Forest (α : Type*) := Finset (Block α)

/-- A forest consists of nonempty, pairwise disjoint lineage blocks. -/
def IsForest {α : Type*} [DecidableEq α] (F : Forest α) : Prop :=
  (∀ B ∈ F, B.Nonempty) ∧
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B

/-- The actual clade created by merging the selected lineage blocks. -/
def unionBlocks {α : Type*} [DecidableEq α] (I : Forest α) : Block α :=
  I.biUnion id

/-- The empty selection denotes a holding step and creates no clade. -/
def merge {α : Type*} [DecidableEq α] (F I : Forest α) : Forest α :=
  if I = ∅ then F else insert (unionBlocks I) (F \ I)

/-- All future arriving lineages are represented by dormant singleton tokens. -/
def singletons {α : Type*} [DecidableEq α] [Fintype α] : Forest α :=
  Finset.univ.image (fun a => {a})

/-- Only blocks entirely contained in the currently active token set are eligible. -/
def eligible {α : Type*} [DecidableEq α] (F : Forest α) (A : Block α) : Forest α :=
  F.filter (fun B => B ⊆ A)

/-- A finite merger schedule. The weight is per selected subset, not per arity. -/
structure Schedule (α : Type*) (r : ℕ) where
  active : Fin r → Block α
  rate : Fin r → ℕ → ℕ → ℝ

/-- States at all times, and the selected subsets at all merger/holding steps. -/
abbrev History (α : Type*) (r : ℕ) :=
  (Fin (r + 1) → Forest α) × (Fin r → Forest α)

/-- A legal partition-merger history; arities are zero (holding) or at least two. -/
def Legal {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}
    (s : Schedule α r) (h : History α r) : Prop :=
  h.1 0 = singletons ∧
  (∀ i, IsForest (h.1 i)) ∧
  ∀ i, h.2 i ⊆ eligible (h.1 i.castSucc) (s.active i) ∧
    (h.2 i = ∅ ∨ 2 ≤ (h.2 i).card) ∧
    h.1 i.succ = merge (h.1 i.castSucc) (h.2 i)

/-- Product weights of legal histories. Invalid paths have zero weight. -/
def historyWeight {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}
    (s : Schedule α r) (h : History α r) : ℝ := by
  classical
  exact if Legal s h then
    ∏ i, s.rate i (eligible (h.1 i.castSucc) (s.active i)).card (h.2 i).card
  else 0

/-- Number of merger-created clades containing the two tagged lineage tokens.
The final root is included; it adds the same constant to every distinct pair. -/
def eventScore {α : Type*} [DecidableEq α] {r : ℕ}
    (h : History α r) (a b : α) : ℝ :=
  ∑ i, if a ∈ unionBlocks (h.2 i) ∧ b ∈ unionBlocks (h.2 i) then 1 else 0

def weightedScore {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}
    (s : Schedule α r) (a b : α) : ℝ :=
  ∑ h : History α r, historyWeight s h * eventScore h a b

def pathMass {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}
    (s : Schedule α r) : ℝ :=
  ∑ h : History α r, historyWeight s h

/-- Laminarity is the combinatorial genealogy condition, including multifurcations. -/
def Laminar {α : Type*} [DecidableEq α] (H : Forest α) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def sharedClades {α : Type*} [DecidableEq α] (H : Forest α) (a b : α) : ℕ :=
  (H.filter (fun C => a ∈ C ∧ b ∈ C)).card

/-- An actual merger below the three-lineage meeting point supplies this witness. -/
def Resolves {α : Type*} [DecidableEq α] (H : Forest α) (a b c : α) : Prop :=
  ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C

def blockEquiv {α β : Type*} (e : α ≃ β) : Block α ≃ Block β :=
  e.finsetCongr

def forestEquiv {α β : Type*} (e : α ≃ β) : Forest α ≃ Forest β :=
  e.finsetCongr.finsetCongr

def renameSchedule {α β : Type*} {r : ℕ} (e : α ≃ β) (s : Schedule α r) :
    Schedule β r where
  active i := blockEquiv e (s.active i)
  rate := s.rate

def historyEquiv {α β : Type*} {r : ℕ} (e : α ≃ β) : History α r ≃ History β r :=
  Equiv.prodCongr
    (Equiv.piCongrRight (fun _ : Fin (r + 1) => forestEquiv e))
    (Equiv.piCongrRight (fun _ : Fin r => forestEquiv e))

/-- Every old block has a containing block after a merger. -/
def Refines {α : Type*} [DecidableEq α] (F G : Forest α) : Prop :=
  ∀ B ∈ F, ∃ C ∈ G, B ⊆ C

/-- The family of all nonempty merger-created clades. -/
def eventClades {α : Type*} [DecidableEq α] {r : ℕ} (h : History α r) : Forest α :=
  (Finset.univ.image (fun i => unionBlocks (h.2 i))).erase ∅

end ExchangeableClades
