module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ColumnReliability

/-- A canonical labelled partition: each element is mapped to its block minimum. -/
abbrev Partition (n : ℕ) :=
  { label : Fin n → Fin n // ∀ i, label i ≤ i ∧ label (label i) = label i }

noncomputable instance (n : ℕ) : Fintype (Partition n) :=
  Fintype.ofFinite _

abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

noncomputable instance (n : ℕ) : Fintype (Edge n) :=
  Fintype.ofFinite _

def pairMatch {n : ℕ} (P : Partition n) (e : Edge n) : ℕ :=
  if P.val e.val.1 = P.val e.val.2 then 1 else 0

noncomputable def count {n : ℕ} (P : Partition n) : ℕ :=
  ∑ e : Edge n, pairMatch P e

def pairTotal (n : ℕ) : ℕ := n.choose 2

noncomputable def threshold {n : ℕ} (t : ℤ) (P : Partition n) : ℝ :=
  if t ≤ (count P : ℤ) then 1 else 0

noncomputable def allCorrect {n : ℕ} (P : Partition n) : ℝ :=
  threshold (pairTotal n : ℤ) P

structure Law (α : Type) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

noncomputable def expectation {α : Type} [Fintype α] (q : Law α) (f : α → ℝ) : ℝ :=
  ∑ a, q.weight a * f a

noncomputable def supportSize {α : Type} [Fintype α] (q : Law α) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => q.weight a ≠ 0)).card

noncomputable def marginals {n : ℕ} (q : Law (Partition n)) : Edge n → ℝ :=
  fun e => expectation q (fun P => pairMatch P e)

def Compatible {n : ℕ} (p : Edge n → ℝ) (q : Law (Partition n)) : Prop :=
  ∀ e, marginals q e = p e

def Coherent {n : ℕ} (p : Edge n → ℝ) : Prop :=
  ∃ q, Compatible p q

abbrev Slot {rows : ℕ} (length : Fin rows → ℕ) :=
  Σ row, Fin (length row)

abbrev Alignment {rows : ℕ} (length : Fin rows → ℕ) :=
  { col : Slot length → Fin (∑ r, length r) //
      ∀ r, StrictMono (fun position : Fin (length r) => col ⟨r, position⟩) }

noncomputable instance {rows : ℕ} (length : Fin rows → ℕ) : Fintype (Alignment length) :=
  Fintype.ofFinite _

def Projects {rows n : ℕ} {length : Fin rows → ℕ} (selected : Fin n → Slot length)
    (A : Alignment length) (P : Partition n) : Prop :=
  ∀ i j, A.val (selected i) = A.val (selected j) ↔ P.val i = P.val j

noncomputable def alignmentMarginals {rows n : ℕ} {length : Fin rows → ℕ}
    (selected : Fin n → Slot length) (q : Law (Alignment length)) : Edge n → ℝ :=
  fun e => expectation q (fun A => if A.val (selected e.val.1) = A.val (selected e.val.2)
    then 1 else 0)

def EventRange {n : ℕ} (p : Edge n → ℝ) (f : Partition n → ℝ) (lo hi : ℝ) : Prop :=
  ∀ y : ℝ, (∃ q : Law (Partition n), Compatible p q ∧ expectation q f = y) ↔ lo ≤ y ∧ y ≤ hi

/-- Each unordered cut uses the side containing the site numbered zero. -/
abbrev Cut (n : ℕ) :=
  { S : Finset (Fin n) // S ≠ Finset.univ ∧ ∃ i ∈ S, i.val = 0 }

noncomputable instance (n : ℕ) : Fintype (Cut n) :=
  Fintype.ofFinite _

noncomputable def separates {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : ℝ := by
  classical
  exact if (e.val.1 ∈ S) ↔ (e.val.2 ∈ S) then 0 else 1

def CutLaw (n : ℕ) := Cut n → ℝ

noncomputable def cutMass {n : ℕ} (x : CutLaw n) : ℝ :=
  ∑ S, x S

noncomputable def cutMarginals {n : ℕ} (x : CutLaw n) : Edge n → ℝ :=
  fun e => ∑ S, x S * separates S.val e

def CutFeasible {n : ℕ} (p : Edge n → ℝ) (x : CutLaw n) : Prop :=
  (∀ S, 0 ≤ x S) ∧ ∀ e, cutMarginals x e = 1 - p e

def block {n : ℕ} (P : Partition n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => P.val j = i)

def blockLabels {n : ℕ} (P : Partition n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => P.val i = i)

def Attainable (n x : ℕ) : Prop := ∃ P : Partition n, count P = x

def AdjacentCounts (n : ℕ) (t : ℤ) (a b : ℕ) : Prop :=
  Attainable n a ∧ Attainable n b ∧ (a : ℤ) < t ∧ t ≤ (b : ℤ) ∧
  (∀ x, Attainable n x → (x : ℤ) < t → x ≤ a) ∧
  (∀ x, Attainable n x → t ≤ (x : ℤ) → b ≤ x)

end ColumnReliability
