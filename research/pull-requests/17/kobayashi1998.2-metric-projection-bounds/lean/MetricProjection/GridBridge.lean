module

public import MetricProjection.Reoptimization
public import Mathlib.Data.List.TakeDrop

@[expose] public section

namespace MetricProjection

/-- The unconsumed input strings at a lattice state. -/
def suffixRows {n L : ℕ} {α : Type} (S : Fin n → List α)
    (s : GridState n L) : Fin n → List α := fun i => (S i).drop (s i).val

theorem advance_within {n L : ℕ} {α : Type} {S : Fin n → List α}
    {s : GridState n L} {m : Move n}
    (hs : ∀ i, (s i).val ≤ (S i).length) (hm : Legal S s m) :
    ∀ i, (advance s m i).val ≤ (S i).length := by
  intro i
  cases hi : m i with
  | false => simpa [advance, hi] using hs i
  | true =>
    have h := hm i hi
    have hb : min ((s i).val + 1) L ≤ (S i).length :=
      (Nat.min_le_left _ _).trans (Nat.succ_le_of_lt h)
    simpa only [advance, hi, ite_true] using hb

/-- The emitted column is exactly the difference between successive suffixes. -/
theorem suffixRows_prepend {n L : ℕ} {α : Type} {S : Fin n → List α}
    (hL : ∀ i, (S i).length ≤ L) {s : GridState n L} {m : Move n}
    (hm : Legal S s m) :
    suffixRows S s = prependRows (emitted S s m) (suffixRows S (advance s m)) := by
  funext i
  cases hi : m i with
  | false => simp [suffixRows, prependRows, emitted, advance, hi]
  | true =>
    have hn := hm i hi
    have hcap : (s i).val + 1 ≤ L := (Nat.succ_le_of_lt hn).trans (hL i)
    have hadv : (advance s m i).val = (s i).val + 1 := by
      simp only [advance, hi, ite_true, Nat.min_eq_left hcap]
    change (S i).drop (s i).val =
      (match emitted S s m i with
       | none => (S i).drop (advance s m i).val
       | some a => a :: (S i).drop (advance s m i).val)
    simp only [emitted, hi, ite_true, List.getElem?_eq_getElem hn, hadv]
    exact List.drop_eq_getElem_cons hn

/-- Every legal lattice path emits an ordinary alignment of the current suffixes. -/
theorem grid_columns_aligns_suffix {n L : ℕ} {α : Type} {S : Fin n → List α}
    (hL : ∀ i, (S i).length ≤ L) {s : GridState n L} {ms : List (Move n)}
    (hs : ∀ i, (s i).val ≤ (S i).length) (h : GridAlignment S s ms) :
    Aligns (suffixRows S s) (columns S s ms) := by
  induction ms generalizing s with
  | nil =>
    cases h with
    | nil ht =>
      intro i
      simp [row, columns, suffixRows, ht i]
  | cons m ms ih =>
    cases h with
    | cons hm ht =>
      have ha := ih (advance_within hs hm) ht
      have hb := prepend_aligns (emitted S s m) ha
      rw [← suffixRows_prepend hL hm] at hb
      exact hb

/-- Every ordinary column alignment of the current suffixes has a legal lattice
encoding with exactly the same columns, including idle all-gap columns. -/
theorem alignment_to_grid_suffix {n L : ℕ} {α : Type} {S : Fin n → List α}
    (hL : ∀ i, (S i).length ≤ L) {s : GridState n L}
    {A : Alignment (Fin n) α} (hs : ∀ i, (s i).val ≤ (S i).length)
    (hA : Aligns (suffixRows S s) A) :
    ∃ ms, GridAlignment S s ms ∧ columns S s ms = A := by
  induction A generalizing s with
  | nil =>
    refine ⟨[], GridAlignment.nil ?_, rfl⟩
    intro i
    have hi := hA i
    change [] = (S i).drop (s i).val at hi
    have hn := List.drop_eq_nil_iff.mp hi.symm
    exact Nat.le_antisymm (hs i) hn
  | cons c A ih =>
    let m : Move n := fun i => (c i).isSome
    have hm : Legal S s m := by
      intro i him
      cases hc : c i with
      | none => simp [m, hc] at him
      | some a =>
        have hlen := congrArg List.length (hA i)
        simp [row, suffixRows, hc] at hlen
        omega
    have he : emitted S s m = c := by
      funext i
      cases hc : c i with
      | none => simp [emitted, m, hc]
      | some a =>
        have hn := hm i (by simp [m, hc])
        have hr := hA i
        simp only [row, List.filterMap_cons, hc, suffixRows] at hr
        rw [List.drop_eq_getElem_cons hn] at hr
        have hh : (S i)[(s i).val] = a := (List.cons.inj hr).1.symm
        simp [emitted, m, hc, List.getElem?_eq_getElem hn, hh]
    have ht : Aligns (suffixRows S (advance s m)) A := by
      intro i
      have hi := hA i
      rw [congrFun (suffixRows_prepend hL hm) i, he] at hi
      cases hc : c i <;> simpa [row, prependRows, hc] using hi
    obtain ⟨ms, hg, hcols⟩ := ih (advance_within hs hm) ht
    refine ⟨m :: ms, GridAlignment.cons hm hg, ?_⟩
    simp only [columns, he, hcols]

/-- Ordinary column alignments and zero-origin lattice paths are equivalent for
any finite strings whose lengths fit in the chosen coordinate bound. -/
theorem aligns_iff_grid {n L : ℕ} {α : Type} (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (A : Alignment (Fin n) α) :
    Aligns S A ↔ ∃ ms, GridAlignment S (zeroState n L) ms ∧
      columns S (zeroState n L) ms = A := by
  have hz : ∀ i, ((zeroState n L) i).val ≤ (S i).length := by
    intro i
    simp [zeroState]
  constructor
  · intro hA
    apply alignment_to_grid_suffix hL hz
    simpa only [Aligns, suffixRows, zeroState, Fin.val_zero, List.drop_zero] using hA
  · rintro ⟨ms, hg, rfl⟩
    simpa only [Aligns, suffixRows, zeroState, Fin.val_zero, List.drop_zero] using
      grid_columns_aligns_suffix hL hz hg

/-- Full reoptimization is consistent on the actual suffix states of the lattice. -/
theorem reoptimized_grid_consistent {n L : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : ∀ a b, 0 ≤ δ a b)
    {C : (Fin n → Fin n → ℚ) → Prop} (hC : ColumnClosed δ C)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (s : GridState n L) (m : Move n)
    (hm : Legal S s m) :
    reoptimizedBound δ C k f (suffixRows S s) ≤
      (columnCost δ S s m : ℝ) +
        reoptimizedBound δ C k f (suffixRows S (advance s m)) := by
  have h := reoptimized_consistent hδ hC k f (emitted S s m)
    (suffixRows S (advance s m))
  rw [← suffixRows_prepend hL hm] at h
  exact h

theorem metric_grid_consistent {n L : ℕ} {α P : Type}
    {δ : Option α → Option α → ℚ} (hδ : MetricScore δ)
    (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n) (S : Fin n → List α)
    (hL : ∀ i, (S i).length ≤ L) (s : GridState n L) (m : Move n)
    (hm : Legal S s m) :
    reoptimizedBound δ PairMetric k f (suffixRows S s) ≤
      (columnCost δ S s m : ℝ) +
        reoptimizedBound δ PairMetric k f (suffixRows S (advance s m)) := by
  exact reoptimized_grid_consistent hδ.nonneg (metric_columnClosed hδ) k f S hL s m hm

/-- All integer hypermetric constraints may be reoptimized at every suffix state. -/
theorem hypermetric_grid_consistent {n L : ℕ} {α P : Type}
    [Fintype α] [DecidableEq α] (k : P → ℕ) (f : ∀ p, Fin (k p) → Fin n)
    (S : Fin n → List α) (hL : ∀ i, (S i).length ≤ L)
    (s : GridState n L) (m : Move n) (hm : Legal S s m) :
    reoptimizedBound unitScore HypermetricPairs k f (suffixRows S s) ≤
      (columnCost unitScore S s m : ℝ) +
        reoptimizedBound unitScore HypermetricPairs k f (suffixRows S (advance s m)) := by
  exact reoptimized_grid_consistent (@unitScore_metric α _).nonneg
    hypermetric_columnClosed k f S hL s m hm

end MetricProjection
