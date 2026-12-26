module

public import ReachableNJ.Pairs
public import ReachableNJ.Run
public import ReachableNJ.Mate

public section

namespace ReachableNJChallenge
open ReachableNJ

section MatrixTargets
variable {α β : Type*}

theorem qScore_pendant [Fintype α] [DecidableEq α]
    (D : Matrix α) (a : α → ℚ) {i j : α} (hij : i ≠ j) :
    qScore (pendant D a) i j = qScore D i j - 2 * ∑ k, a k := by
  exact ReachableNJ.qScore_pendant D a hij

theorem reduce_pendant [DecidableEq α] (D : Matrix (Sum Bool α))
    (a : Sum Bool α → ℚ) :
    reduce (pendant D a) = pendant (reduce D) (fun x =>
      match x with | none => 0 | some i => a (.inr i)) := by
  exact ReachableNJ.reduce_pendant D a

end MatrixTargets

section ForceTargets
variable {α : Type*} [Fintype α]

theorem forces_expand (E : Matrix (Option α)) (B : ℚ)
    (hk : 3 ≤ Fintype.card α) (hB : 1 ≤ B)
    (hE : HollowSymmetric E) (hb : Bounded E B) :
    Forces (expand E (8 * ((Fintype.card α : ℚ) + 2) * B)) := by
  exact ReachableNJ.forces_expand E B hk hB hE hb

end ForceTargets

section ScheduleTargets

theorem strict_metric_realization {n : ℕ} (s : Schedule n) (hn : 4 ≤ n) :
    ∃ D : Matrix (Fin n), StrictMetric D ∧ Realizes s D ∧
      (∀ i j, ∃ z : ℤ, D i j = (z : ℚ)) ∧
      (∀ i j, i ≠ j → 2 * (amplitude s : ℚ) + 1 ≤ D i j ∧
        D i j ≤ 4 * (amplitude s : ℚ) + 1) ∧
      amplitude s ≤ (8 * n) ^ steps s ∧ steps s ≤ n - 4 := by
  exact ReachableNJ.strict_metric_realization s hn

end ScheduleTargets

section OccurrencesTargets
variable {α : Type*}

theorem disjoint_initial_occurrences [DecidableEq α] {m : ℕ} (taxon : ℕ → α) :
    Function.Injective (fun p : Fin m × Fin 4 =>
      occurrenceLabel taxon 0 (occurrence p.1 p.2)) := by
  exact ReachableNJ.disjoint_initial_occurrences taxon

theorem label_transition [DecidableEq α] (taxon : ℕ → α) (p i : ℕ) :
    occurrenceLabel taxon (p + 1) i = absorb (taxon p) p (occurrenceLabel taxon p i) := by
  exact ReachableNJ.label_transition taxon p i

theorem first_step_unchanged [DecidableEq α] (taxon : ℕ → α) (p : ℕ) (hp : FirstOccurrence taxon p) :
    occurrenceLabel taxon (p + 1) = occurrenceLabel taxon p := by
  exact ReachableNJ.first_step_unchanged taxon p hp

theorem nonfirst_step_labels [DecidableEq α] (taxon : ℕ → α) (p : ℕ) (hp : ¬FirstOccurrence taxon p) :
    occurrenceLabel taxon p p = (taxon p, some p) ∧
      ∃ j < p, occurrenceLabel taxon p j = (taxon p, none) := by
  exact ReachableNJ.nonfirst_step_labels taxon p hp

theorem no_row_contains_both [DecidableEq α] {m : ℕ} (taxon : ℕ → α) (s p : ℕ) (i : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) :
    ¬ ((taxon p, none) ∈ Quartet.taxa (currentProfile taxon s i) ∧
      (taxon p, some p) ∈ Quartet.taxa (currentProfile taxon s i)) := by
  exact ReachableNJ.no_row_contains_both taxon s p i hi

theorem current_pair_tree [DecidableEq α] {m : ℕ} (taxon : ℕ → α) (s : ℕ) (i j : Fin m)
    (hi : Quartet.Good (sourceProfile taxon i)) (hj : Quartet.Good (sourceProfile taxon j))
    (hs : Quartet.SideSeparated (sourceProfile taxon i) (sourceProfile taxon j)) :
    ∃ t : ReachableNJ.Tree (α × Option ℕ), t.WellFormed ∧
      t.leaves = Quartet.taxa (currentProfile taxon s i) ∪
        Quartet.taxa (currentProfile taxon s j) ∧
      t.Displays (currentProfile taxon s i) ∧ t.Displays (currentProfile taxon s j) := by
  exact ReachableNJ.current_pair_tree taxon s i j hi hj hs

theorem terminal_compatibility_iff [DecidableEq α] {m : ℕ} (taxon : ℕ → α) :
    Compatible (currentProfile (m := m) taxon (4 * m)) ↔
      Compatible (sourceProfile (m := m) taxon) := by
  exact ReachableNJ.terminal_compatibility_iff taxon

end OccurrencesTargets

section MainTargets
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

theorem compatible_preimage [Fintype ι] (Q : ι → Quartet α) (f : α → β)
    (h : Compatible (fun i => Quartet.map f (Q i))) : Compatible Q := by
  exact ReachableNJ.compatible_preimage Q f h

end MainTargets

section MainTargets
variable {α : Type*} [DecidableEq α]

theorem initial_compatible {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    Compatible (currentProfile (m := m) taxon 0) := by
  exact ReachableNJ.initial_compatible taxon hm

theorem compatible_prefix {m : ℕ} (taxon : ℕ → α) (s : ℕ)
    (h : Compatible (sourceProfile (m := m) taxon)) :
    Compatible (currentProfile (m := m) taxon s) := by
  exact ReachableNJ.compatible_prefix taxon s h

theorem first_bad_update {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    ¬Compatible (sourceProfile (m := m) taxon) ↔
    ∃ p < 4 * m, ¬FirstOccurrence taxon p ∧
      (∀ s ≤ p, Compatible (currentProfile (m := m) taxon s)) ∧
      ¬Compatible (currentProfile (m := m) taxon (p+1)) := by
  exact ReachableNJ.first_bad_update taxon hm

end MainTargets

section MainTargets
variable {α ι : Type*} [DecidableEq α]

theorem feasible_singleton (Q : ι → Quartet α) (h : ∀ i, Quartet.Good (Q i)) (x : α) :
    Feasible Q {x} := by
  exact ReachableNJ.feasible_singleton Q h x

theorem feasible_split (Q : ι → Quartet α) (S : Finset α) (hs : 2 ≤ S.card) :
    Feasible Q S ↔ ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ SplitOK Q A B ∧ Feasible Q A ∧ Feasible Q B := by
  exact ReachableNJ.feasible_split Q S hs

theorem private_reduction (Q : ι → Quartet α) (S : Finset α) (q : Quartet α)
    (hgood : Quartet.Good q) (hq : ∀ j, q j ∈ S)
    (hrest : ∀ i j, Q i j ∈ S.erase (q 0)) :
    (∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = S ∧ t.Displays q ∧ ∀ i, t.Displays (Q i)) ↔
      Feasible Q (S.erase (q 0)) := by
  exact ReachableNJ.private_reduction Q S q hgood hq hrest

theorem exact_progress (Q : ι → Quartet α) (S : Finset α)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (hn : 2 ≤ S.card) (hf : Feasible Q S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Allowed Q S x y := by
  exact ReachableNJ.exact_progress Q S hg hm hn hf

theorem exact_lift (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (ha : Allowed Q S x y) : Feasible Q S := by
  exact ReachableNJ.exact_lift Q S x y hx hne hm ha

end MainTargets

section MainTargets
variable {α ι : Type*} [DecidableEq α]

theorem compatible_feasible [Fintype ι] (Q : ι → Quartet α) :
    Compatible Q ↔ Feasible Q (profileTaxa Q) := by
  exact ReachableNJ.compatible_feasible Q

end MainTargets

section MainTargets
variable {α : Type*} [DecidableEq α]

theorem collapsed_side (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 1)
    (hm : q 0 ∈ t.leaves) (h2 : q 2 ≠ q 0) (h3 : q 3 ≠ q 0) : t.Displays q := by
  exact ReachableNJ.collapsed_side t q h hm h2 h3

theorem collapsed_conflict (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 2) :
    ¬ t.Displays q := by
  exact ReachableNJ.collapsed_conflict t q h

end MainTargets

section PairsTargets
variable {α : Type*} [DecidableEq α]

theorem pairwise_tree_iff (q r : Quartet α) (hq : Quartet.Good q) (hr : Quartet.Good r) :
    Quartet.SideSeparated q r ↔
      ∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = Quartet.taxa q ∪ Quartet.taxa r ∧
        t.Displays q ∧ t.Displays r := by
  exact ReachableNJ.pairwise_tree_iff q r hq hr

theorem obstruction_incompatible :
    (∀ i, Quartet.Good (obstruction i)) ∧
    (∀ i j, Quartet.SideSeparated (obstruction i) (obstruction j)) ∧
    ¬ Compatible obstruction := by
  exact ReachableNJ.obstruction_incompatible

end PairsTargets

section UpdateTargets
variable {α ι : Type*} [DecidableEq α]

theorem allowed_iff_surviving (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S) :
    Allowed Q S x y ↔
      (∀ i, Apart (Quartet.map (identify x y) (Q i))) ∧
      Feasible (surviving Q x y) (S.erase y) := by
  exact ReachableNJ.allowed_iff_surviving Q S x y hx hne hm

end UpdateTargets

section CherryTargets
variable {α ι : Type*} [DecidableEq α]

theorem graft_witness (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (apart : ∀ i, Apart (Quartet.map (identify x y) (Q i)))
    (t : ReachableNJ.Tree α) (ht : t.WellFormed) (he : t.leaves = S.erase y)
    (hd : ∀ i, t.Displays (surviving Q x y i)) :
    (Tree.graft x y t).WellFormed ∧ (Tree.graft x y t).leaves = S ∧
      Tree.Siblings x y (Tree.graft x y t) ∧ ∀ i, (Tree.graft x y t).Displays (Q i) := by
  exact ReachableNJ.graft_witness Q S x y hx hy hne hm apart t ht he hd

theorem allowed_iff_siblings (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S) :
    Allowed Q S x y ↔ ∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = S ∧
      Tree.Siblings x y t ∧ ∀ i, t.Displays (Q i) := by
  exact ReachableNJ.allowed_iff_siblings Q S x y hx hy hne hg hm

end CherryTargets

section RunTargets
variable {α ι : Type*} [DecidableEq α]

theorem active_compatibility_iff [Fintype ι] (Q : ι → Quartet α) (S : Finset α)
    (ne : S.Nonempty) (hm : ∀ i j, Q i j ∈ S) :
    Feasible Q S ↔ IsEmpty ι ∨ Compatible Q := by
  exact ReachableNJ.active_compatibility_iff Q S ne hm

theorem maximal_run_exists (Q : ι → Quartet α) (S : Finset α) (ne : S.Nonempty) :
    ∃ joins z, ExactRun Q S joins z := by
  exact ReachableNJ.maximal_run_exists Q S ne

theorem exact_run_iff (Q : ι → Quartet α) (S : Finset α)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (joins : List (α × α)) (z : α) (run : ExactRun Q S joins z) :
    Feasible Q S ↔ joins.length + 1 = S.card ∧ (rebuild z joins).WellFormed ∧
      (rebuild z joins).leaves = S ∧ ∀ i, (rebuild z joins).Displays (Q i) := by
  exact ReachableNJ.exact_run_iff Q S hg hm joins z run

end RunTargets

section MateTargets
variable {α ι : Type*} [DecidableEq α]

theorem fixed_mate_allowed (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (mate : ∀ i, y ∈ Quartet.taxa (Q i) → PairedWith (Q i) x y) :
    Allowed Q S x y ↔ Feasible (withoutLabel Q y) (S.erase y) := by
  exact ReachableNJ.fixed_mate_allowed Q S x y hx hne hg hm mate

theorem fixed_mate_reduction (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (mate : ∀ i, y ∈ Quartet.taxa (Q i) → PairedWith (Q i) x y) :
    Feasible Q S ↔ Feasible (withoutLabel Q y) (S.erase y) := by
  exact ReachableNJ.fixed_mate_reduction Q S x y hx hne hg hm mate

end MateTargets

end ReachableNJChallenge
