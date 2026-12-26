module

public import MetricProjection.Main
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace MetricProjection

open scoped BigOperators

abbrev GridState (n L : ℕ) := Fin n → Fin (L + 1)
abbrev Move (n : ℕ) := Fin n → Bool

def zeroState (n L : ℕ) : GridState n L := fun _ => 0

def advance {n L : ℕ} (s : GridState n L) (m : Move n) : GridState n L :=
  fun i => if m i then ⟨min (s i + 1) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ else s i

def emitted {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (m : Move n) : Fin n → Option α :=
  fun i => if m i then (S i)[(s i).val]? else none

def Legal {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (m : Move n) : Prop :=
  ∀ i, m i = true → (s i).val < (S i).length

def Terminal {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : Prop := ∀ i, (s i).val = (S i).length

/-- A lattice alignment of the supplied strings; idle all-gap columns are harmless. -/
inductive GridAlignment {n L : ℕ} {α : Type} (S : Fin n → List α) :
    GridState n L → List (Move n) → Prop
  | nil {s} : Terminal S s → GridAlignment S s []
  | cons {s m ms} : Legal S s m → GridAlignment S (advance s m) ms →
      GridAlignment S s (m :: ms)

def columns {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : List (Move n) → Alignment (Fin n) α
  | [] => []
  | m :: ms => emitted S s m :: columns S (advance s m) ms

def columnCost {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (s : GridState n L) (m : Move n) : ℚ :=
  ∑ i, ∑ j, if i < j then δ (emitted S s m i) (emitted S s m j) else 0

def pathCost {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (s : GridState n L) : List (Move n) → ℚ
  | [] => 0
  | m :: ms => columnCost δ S s m + pathCost δ S (advance s m) ms

/-- Finite Bellman inequalities certify lower bounds without trusting the program
that produced the table. -/
def ValidPotential {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (φ : GridState n L → ℚ) : Prop :=
  (∀ s, Terminal S s → φ s = 0) ∧
  ∀ s m, Legal S s m → φ s ≤ columnCost δ S s m + φ (advance s m)

instance {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (m : Move n) : Decidable (Legal S s m) := by
  unfold Legal
  infer_instance

instance {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : Decidable (Terminal S s) := by
  unfold Terminal
  infer_instance

instance {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (φ : GridState n L → ℚ) :
    Decidable (ValidPotential δ S φ) := by
  unfold ValidPotential
  infer_instance

def follows {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : List (Move n) → Bool
  | [] => decide (Terminal S s)
  | m :: ms => decide (Legal S s m) && follows S (advance s m) ms

theorem follows_iff {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) (ms : List (Move n)) :
    follows S s ms = true ↔ GridAlignment S s ms := by
  induction ms generalizing s with
  | nil =>
    simp only [follows, decide_eq_true_eq]
    constructor
    · exact GridAlignment.nil
    · intro h; cases h with | nil ht => exact ht
  | cons m ms ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hl, ht⟩
      exact GridAlignment.cons hl ht
    · intro h; cases h with | cons hl ht => exact ⟨hl, ht⟩

theorem potential_bound {n L : ℕ} {α : Type} {δ : Option α → Option α → ℚ}
    {S : Fin n → List α} {φ : GridState n L → ℚ}
    (hφ : ValidPotential δ S φ) {s : GridState n L} {ms : List (Move n)}
    (hA : GridAlignment S s ms) : φ s ≤ pathCost δ S s ms := by
  induction hA with
  | nil h => simp only [pathCost]; exact le_of_eq (hφ.1 _ h)
  | cons hlegal hA ih =>
    simp only [pathCost]
    linarith [hφ.2 _ _ hlegal]

theorem spCost_cons {I α : Type} [Fintype I] [LinearOrder I]
    (δ : Option α → Option α → ℚ) (c : I → Option α) (A : Alignment I α) :
    spCost δ (c :: A) =
      (∑ i, ∑ j, if i < j then δ (c i) (c j) else 0) + spCost δ A := by
  simp only [spCost, pairCost_cons]
  simp_rw [ite_add_zero, Finset.sum_add_distrib]

theorem pathCost_eq_spCost {n L : ℕ} {α : Type} (δ : Option α → Option α → ℚ)
    (S : Fin n → List α) (s : GridState n L) (ms : List (Move n)) :
    pathCost δ S s ms = spCost δ (columns S s ms) := by
  induction ms generalizing s with
  | nil => simp [pathCost, columns, spCost, pairCost]
  | cons m ms ih => simp [pathCost, columns, spCost_cons, columnCost, ih]

theorem project_grid {n k L : ℕ} {α : Type} (f : Fin k → Fin n)
    {S : Fin n → List α} {s : GridState n L} {ms : List (Move n)}
    (h : GridAlignment S s ms) :
    GridAlignment (S ∘ f) (s ∘ f) (ms.map (fun m => m ∘ f)) := by
  induction h with
  | nil h =>
    apply GridAlignment.nil
    intro i
    exact h (f i)
  | cons hlegal h ih =>
    apply GridAlignment.cons
    · intro i hi
      exact hlegal (f i) hi
    · exact ih

theorem project_columns {n k L : ℕ} {α : Type} (f : Fin k → Fin n)
    (S : Fin n → List α) (s : GridState n L) (ms : List (Move n)) :
    columns (S ∘ f) (s ∘ f) (ms.map (fun m => m ∘ f)) =
      project f (columns S s ms) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, columns, project, List.map_cons]
    congr 1
    exact ih (advance s m)

end MetricProjection
