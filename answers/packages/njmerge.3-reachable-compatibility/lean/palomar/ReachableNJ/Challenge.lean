import Mathlib

namespace ReachableNJ

open scoped BigOperators

abbrev Matrix (α : Type*) := α → α → ℚ

def HollowSymmetric {α : Type*} (D : Matrix α) : Prop :=
  (∀ i, D i i = 0) ∧ ∀ i j, D i j = D j i

def Bounded {α : Type*} (D : Matrix α) (B : ℚ) : Prop :=
  ∀ i j, -B ≤ D i j ∧ D i j ≤ B

def row {α : Type*} [Fintype α] (D : Matrix α) (i : α) : ℚ := ∑ j, D i j

def qScore {α : Type*} [Fintype α] (D : Matrix α) (i j : α) : ℚ :=
  ((Fintype.card α : ℚ) - 2) * D i j - row D i - row D j

def pull {α β : Type*} (e : α ≃ β) (D : Matrix β) : Matrix α :=
  fun i j => D (e i) (e j)

def pendant {α : Type*} [DecidableEq α] (D : Matrix α) (a : α → ℚ) : Matrix α :=
  fun i j => D i j + a i + a j - if i = j then 2 * a i else 0

def expand {α : Type*} (E : Matrix (Option α)) (M : ℚ) : Matrix (Sum Bool α)
  | .inl b, .inl c => if b = c then 0 else -M
  | .inl _, .inr i => E none (some i)
  | .inr i, .inl _ => E (some i) none
  | .inr i, .inr j => E (some i) (some j)

def reduce {α : Type*} (D : Matrix (Sum Bool α)) : Matrix (Option α)
  | none, none => 0
  | none, some i => (D (.inl false) (.inr i) + D (.inl true) (.inr i)
      - D (.inl false) (.inl true)) / 2
  | some i, none => (D (.inr i) (.inl false) + D (.inr i) (.inl true)
      - D (.inl false) (.inl true)) / 2
  | some i, some j => D (.inr i) (.inr j)

def Forces {α : Type*} [Fintype α] (D : Matrix (Sum Bool α)) : Prop :=
  (∀ i, qScore D (.inl false) (.inl true) < qScore D (.inl false) (.inr i)) ∧
  (∀ i, qScore D (.inl false) (.inl true) < qScore D (.inl true) (.inr i)) ∧
  ∀ i j, i ≠ j → qScore D (.inl false) (.inl true) < qScore D (.inr i) (.inr j)

def StrictMetric {α : Type*} (D : Matrix α) : Prop :=
  HollowSymmetric D ∧ (∀ i j, i ≠ j → 0 < D i j) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D i j < D i k + D k j

inductive Schedule : ℕ → Type
  | done (n : ℕ) : Schedule n
  | join {k : ℕ} (hk : 3 ≤ k)
      (e : Fin (k + 2) ≃ Sum Bool (Fin k))
      (f : Option (Fin k) ≃ Fin (k + 1))
      (tail : Schedule (k + 1)) : Schedule (k + 2)

def steps : {n : ℕ} → Schedule n → ℕ
  | _, .done _ => 0
  | _, .join _ _ _ tail => steps tail + 1

def amplitude : {n : ℕ} → Schedule n → ℕ
  | _, .done _ => 1
  | _, .join (k := k) _ _ _ tail => 8 * (k + 2) * amplitude tail

def Realizes : {n : ℕ} → Schedule n → Matrix (Fin n) → Prop
  | _, .done _, _ => True
  | _, .join _ e f tail, D =>
      Forces (pull e.symm D) ∧ Realizes tail (pull f.symm (reduce (pull e.symm D)))


abbrev Quartet (α : Type*) := Fin 4 → α

namespace Quartet
variable {α β : Type*}
def Good (q : Quartet α) : Prop := Function.Injective q
def map (f : α → β) (q : Quartet α) : Quartet β := f ∘ q
def taxa [DecidableEq α] (q : Quartet α) : Finset α := Finset.univ.image q
def side [DecidableEq α] (q : Quartet α) (b : Bool) : Finset α :=
  if b then {q 2, q 3} else {q 0, q 1}
def SideSeparated [DecidableEq α] (q r : Quartet α) : Prop :=
  ∃ b c : Bool, Disjoint (side q b) (side r c)

end Quartet
inductive Tree (α : Type*)
  | leaf (label : α)
  | node (left right : Tree α)

namespace Tree
variable {α β : Type*}
def map (f : α → β) : Tree α → Tree β
  | leaf x => leaf (f x)
  | node l r => node (map f l) (map f r)
def leaves [DecidableEq α] : Tree α → Finset α
  | leaf x => {x}
  | node l r => leaves l ∪ leaves r
def WellFormed [DecidableEq α] : Tree α → Prop
  | leaf _ => True
  | node l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)
def Separates [DecidableEq α] (S : Finset α) (q : Quartet α) : Prop :=
  (q 0 ∈ S ∧ q 1 ∈ S ∧ q 2 ∉ S ∧ q 3 ∉ S) ∨
  (q 2 ∈ S ∧ q 3 ∈ S ∧ q 0 ∉ S ∧ q 1 ∉ S)
def Displays [DecidableEq α] : Tree α → Quartet α → Prop
  | leaf x, q => Separates {x} q
  | node l r, q => Separates (leaves (node l r)) q ∨ Displays l q ∨ Displays r q
def extend (xs : List α) (t : Tree α) : Tree α :=
  xs.foldr (fun x u => node (leaf x) u) t
def cherry (q : Quartet α) (b : Bool) : Tree α :=
  if b then node (leaf (q 2)) (leaf (q 3)) else node (leaf (q 0)) (leaf (q 1))

end Tree
def profileTaxa {ι α : Type*} [Fintype ι] [DecidableEq α] (Q : ι → Quartet α) : Finset α :=
  (Finset.univ : Finset (ι × Fin 4)).image (fun p => Q p.1 p.2)
def Compatible {ι α : Type*} [Fintype ι] [DecidableEq α] (Q : ι → Quartet α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = profileTaxa Q ∧ ∀ i, t.Displays (Q i)
def liftTaxon {α : Type*} (x : α) : α × Option ℕ := (x, none)

section OccurrenceDefinitions
variable {α : Type*} [DecidableEq α]
def FirstOccurrence (taxon : ℕ → α) (i : ℕ) : Prop :=
  ∀ j, j < i → taxon j ≠ taxon i
noncomputable def occurrenceLabel (taxon : ℕ → α) (s i : ℕ) : α × Option ℕ := by
  classical
  exact (taxon i, if i < s ∨ FirstOccurrence taxon i then none else some i)
def occurrence {m : ℕ} (i : Fin m) (j : Fin 4) : ℕ := 4 * i.val + j.val
def sourceProfile {m : ℕ} (taxon : ℕ → α) (i : Fin m) : Quartet α :=
  fun j => taxon (occurrence i j)
noncomputable def currentProfile {m : ℕ} (taxon : ℕ → α) (s : ℕ)
    (i : Fin m) : Quartet (α × Option ℕ) := fun j => occurrenceLabel taxon s (occurrence i j)
def absorb (x : α) (p : ℕ) (l : α × Option ℕ) : α × Option ℕ :=
  if l = (x, some p) then (x, none) else l

end OccurrenceDefinitions

section Subproblems
variable {α ι : Type*} [DecidableEq α]

/-- A quartet is required inside a subtree containing at least three of its labels. -/
def Required (S : Finset α) (q : Quartet α) : Prop :=
  (q 0 ∈ S ∧ q 1 ∈ S ∧ (q 2 ∈ S ∨ q 3 ∈ S)) ∨
  (q 2 ∈ S ∧ q 3 ∈ S ∧ (q 0 ∈ S ∨ q 1 ∈ S))

def Feasible (Q : ι → Quartet α) (S : Finset α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = S ∧ ∀ i, Required S (Q i) → t.Displays (Q i)

def SplitOK (Q : ι → Quartet α) (A B : Finset α) : Prop :=
  ∀ i, Required (A ∪ B) (Q i) →
    Required A (Q i) ∨ Required B (Q i) ∨ Tree.Separates A (Q i) ∨ Tree.Separates B (Q i)

def identify (x y z : α) := if z = y then x else z

def Allowed (Q : ι → Quartet α) (S : Finset α) (x y : α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = S.erase y ∧
    ∀ i, t.Displays (Quartet.map (identify x y) (Q i))

end Subproblems

end ReachableNJ

namespace ReachableNJChallenge
open ReachableNJ

section MatrixTargets
variable {α β : Type*}

theorem qScore_pendant [Fintype α] [DecidableEq α]
    (D : Matrix α) (a : α → ℚ) {i j : α} (hij : i ≠ j) :
    qScore (pendant D a) i j = qScore D i j - 2 * ∑ k, a k := by
  sorry

theorem reduce_pendant [DecidableEq α] (D : Matrix (Sum Bool α))
    (a : Sum Bool α → ℚ) :
    reduce (pendant D a) = pendant (reduce D) (fun x =>
      match x with | none => 0 | some i => a (.inr i)) := by
  sorry

end MatrixTargets

section ForceTargets
variable {α : Type*} [Fintype α]

theorem forces_expand (E : Matrix (Option α)) (B : ℚ)
    (hk : 3 ≤ Fintype.card α) (hB : 1 ≤ B)
    (hE : HollowSymmetric E) (hb : Bounded E B) :
    Forces (expand E (8 * ((Fintype.card α : ℚ) + 2) * B)) := by
  sorry

end ForceTargets

section ScheduleTargets

theorem strict_metric_realization {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) :
    ∃ D : Matrix (Fin n), StrictMetric D ∧ Realizes s D ∧
      (∀ i j, ∃ z : ℤ, D i j = (z : ℚ)) ∧
      (∀ i j, i ≠ j → 2 * (amplitude s : ℚ) + 1 ≤ D i j ∧
        D i j ≤ 4 * (amplitude s : ℚ) + 1) ∧
      amplitude s ≤ (8 * n) ^ steps s ∧ steps s ≤ n - 4 := by
  sorry

end ScheduleTargets

section OccurrencesTargets
variable {α : Type*} [DecidableEq α]

theorem disjoint_initial_occurrences {m : ℕ} (taxon : ℕ → α) :
    Function.Injective (fun p : Fin m × Fin 4 =>
      occurrenceLabel taxon 0 (occurrence p.1 p.2)) := by
  sorry

theorem label_transition (taxon : ℕ → α) (p i : ℕ) :
    occurrenceLabel taxon (p + 1) i = absorb (taxon p) p (occurrenceLabel taxon p i) := by
  sorry

theorem first_step_unchanged (taxon : ℕ → α) (p : ℕ) (hp : FirstOccurrence taxon p) :
    occurrenceLabel taxon (p + 1) = occurrenceLabel taxon p := by
  sorry

theorem nonfirst_step_labels (taxon : ℕ → α) (p : ℕ) (hp : ¬FirstOccurrence taxon p) :
    occurrenceLabel taxon p p = (taxon p, some p) ∧
      ∃ j < p, occurrenceLabel taxon p j = (taxon p, none) := by
  sorry

theorem no_row_contains_both {m : ℕ} (taxon : ℕ → α) (s p : ℕ) (i : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) :
    ¬ ((taxon p, none) ∈ Quartet.taxa (currentProfile taxon s i) ∧
      (taxon p, some p) ∈ Quartet.taxa (currentProfile taxon s i)) := by
  sorry

theorem current_pair_tree {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i j : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) (hj : Quartet.Good (sourceProfile taxon j))
    (hs : Quartet.SideSeparated (sourceProfile taxon i) (sourceProfile taxon j)) :
    ∃ t : ReachableNJ.Tree (α × Option ℕ), t.WellFormed ∧
      t.leaves = Quartet.taxa (currentProfile taxon s i) ∪
        Quartet.taxa (currentProfile taxon s j) ∧
      t.Displays (currentProfile taxon s i) ∧ t.Displays (currentProfile taxon s j) := by
  sorry

theorem terminal_compatibility_iff {m : ℕ} (taxon : ℕ → α) :
    Compatible (currentProfile (m := m) taxon (4 * m)) ↔
      Compatible (sourceProfile (m := m) taxon) := by
  sorry

end OccurrencesTargets

section MainTargets
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

theorem compatible_preimage [Fintype ι] (Q : ι → Quartet α) (f : α → β)
    (h : Compatible (fun i => Quartet.map f (Q i))) : Compatible Q := by
  sorry

end MainTargets

section MainTargets
variable {α : Type*} [DecidableEq α]

theorem initial_compatible {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    Compatible (currentProfile (m := m) taxon 0) := by
  sorry

theorem compatible_prefix {m : ℕ} (taxon : ℕ → α) (s : ℕ)
    (h : Compatible (sourceProfile (m := m) taxon)) :
    Compatible (currentProfile (m := m) taxon s) := by
  sorry

theorem first_bad_update {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    ¬Compatible (sourceProfile (m := m) taxon) ↔
    ∃ p < 4 * m, ¬FirstOccurrence taxon p ∧
      (∀ s ≤ p, Compatible (currentProfile (m := m) taxon s)) ∧
      ¬Compatible (currentProfile (m := m) taxon (p+1)) := by
  sorry

end MainTargets

section MainTargets
variable {α ι : Type*} [DecidableEq α]

theorem feasible_singleton (Q : ι → Quartet α) (h : ∀ i, Quartet.Good (Q i)) (x : α) :
    Feasible Q {x} := by
  sorry

theorem feasible_split (Q : ι → Quartet α) (S : Finset α) (hs : 2 ≤ S.card) :
    Feasible Q S ↔ ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ SplitOK Q A B ∧ Feasible Q A ∧ Feasible Q B := by
  sorry

theorem private_reduction (Q : ι → Quartet α) (S : Finset α) (q : Quartet α)
    (hgood : Quartet.Good q) (hq : ∀ j, q j ∈ S)
    (hrest : ∀ i j, Q i j ∈ S.erase (q 0)) :
    (∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = S ∧ t.Displays q ∧ ∀ i, t.Displays (Q i)) ↔
      Feasible Q (S.erase (q 0)) := by
  sorry

theorem exact_progress (Q : ι → Quartet α) (S : Finset α)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (hn : 2 ≤ S.card) (hf : Feasible Q S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Allowed Q S x y := by
  sorry

theorem exact_lift (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (ha : Allowed Q S x y) : Feasible Q S := by
  sorry

end MainTargets

section MainTargets
variable {α ι : Type*} [DecidableEq α]

theorem compatible_feasible [Fintype ι] (Q : ι → Quartet α) :
    Compatible Q ↔ Feasible Q (profileTaxa Q) := by
  sorry

end MainTargets

section MainTargets
variable {α : Type*} [DecidableEq α]

theorem collapsed_side (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 1)
    (hm : q 0 ∈ t.leaves) (h2 : q 2 ≠ q 0) (h3 : q 3 ≠ q 0) : t.Displays q := by
  sorry

theorem collapsed_conflict (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 2) :
    ¬ t.Displays q := by
  sorry

end MainTargets

end ReachableNJChallenge
