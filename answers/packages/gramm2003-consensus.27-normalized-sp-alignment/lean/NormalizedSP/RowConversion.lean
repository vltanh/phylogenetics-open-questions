import NormalizedSP.Compression
import NormalizedSP.Conversion

namespace NormalizedSP

/-- Transpose actual padded rows into an ordered list of ordinary columns. -/
def rowsToColumns {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) : List (Fin q → Option A) :=
  List.ofFn (fun j => fun i => rows i j)

theorem row_spell_filterMap {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) (i : Fin q) :
    spellColumns cs i = (cs.map (fun c => c i)).filterMap id := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : c i <;> simp [spellColumns, h, ih]

/-- Transposition preserves literal erasure of every padded input row. -/
theorem rows_to_columns_spell {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) (i : Fin q) :
    spellColumns (rowsToColumns rows) i = decodeRow (rows i) := by
  rw [row_spell_filterMap]
  simp [rowsToColumns, decodeRow, List.map_ofFn, Function.comp_def]

/-- The cross term in weighted row Hamming distance commutes with coordinate summation. -/
theorem weighted_row_cross_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (r : Fin n → A) (ys : List (ℕ × (Fin n → A))) :
    (ys.map fun z => z.1 * hamming r z.2).sum =
      ∑ j, (ys.map fun z => z.1 * discrete (r j) (z.2 j)).sum := by
  simpa only [hamming, Finset.mul_sum] using
    (list_sum_finset_swap ys (fun z j => z.1 * discrete (r j) (z.2 j)))

/-- Exact weighted Fubini identity, including arbitrary multiplicities and zero weights. -/
theorem weighted_row_column_sum {A : Type*} [DecidableEq A] {n : ℕ}
    (ys : List (ℕ × (Fin n → A))) :
    weightedCost hamming ys =
      ∑ j, weightedCost discrete (ys.map fun z => (z.1, z.2 j)) := by
  induction ys with
  | nil => simp [weightedCost]
  | cons z ys ih =>
    rcases z with ⟨w, r⟩
    simp only [weightedCost, List.map_cons, Prod.fst, Prod.snd, List.map_map]
    rw [weighted_row_cross_sum, ih]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, Function.comp_def]

/-- Recursive column scoring equals its list-sum form. -/
theorem row_columns_weight_sum {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) :
    columnsWeight weights cs = (cs.map (columnWeight weights)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [columnsWeight, ih]

/-- Concrete transposition preserves the complete weighted SP objective. -/
theorem rows_to_columns_cost {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    columnsWeight weights (rowsToColumns rows) =
      weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
  calc
    columnsWeight weights (rowsToColumns rows) =
        ∑ j, columnWeight weights (fun i => rows i j) := by
          simp [row_columns_weight_sum, rowsToColumns, List.map_ofFn, List.sum_ofFn]
    _ = weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
      simpa [columnWeight, List.map_ofFn, Function.comp_def] using
        (weighted_row_column_sum (List.ofFn fun i => (weights i, rows i))).symm

/-- Remove exactly all-gap columns, without reordering any surviving column. -/
noncomputable def removeGapColumns {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) : List (Fin q → Option A) := by
  classical
  exact cs.filter (fun c => decide (∃ i, c i ≠ none))

theorem remove_gap_columns_nonempty {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) : NonemptyColumns (removeGapColumns cs) := by
  classical
  intro c hc
  have h := (List.mem_filter.mp hc).2
  exact of_decide_eq_true h

/-- Removing all-gap columns leaves the ordered ungapped words unchanged. -/
theorem remove_gap_columns_spell {A : Type*} {q : ℕ}
    (cs : List (Fin q → Option A)) (i : Fin q) :
    spellColumns (removeGapColumns cs) i = spellColumns cs i := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : ∃ k, c k ≠ none
    · simpa [removeGapColumns, hc, spellColumns] using
        congrArg (fun xs : List A => (c i).toList ++ xs) ih
    · have hi : c i = none := by
        by_contra h
        exact hc ⟨i,h⟩
      simpa [removeGapColumns, hc, spellColumns, hi] using ih

/-- A weighted class list whose symbols all coincide has zero column score. -/
theorem row_constant_weight_zero {A : Type*} [DecidableEq A]
    (ws : List ℕ) (a : A) : weightedCost discrete (ws.map fun w => (w,a)) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [weightedCost, discrete, List.map_map, Function.comp_def, ih]

theorem all_gap_column_zero {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) (hc : ∀ i, c i = none) :
    columnWeight weights c = 0 := by
  have he : c = fun _ => none := funext hc
  subst c
  simpa only [columnWeight, List.map_ofFn, Function.comp_def] using
    row_constant_weight_zero (List.ofFn weights) (none : Option A)

/-- All-gap deletion preserves the exact weighted SP score. -/
theorem remove_gap_columns_weight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) :
    columnsWeight weights (removeGapColumns cs) = columnsWeight weights cs := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : ∃ i, c i ≠ none
    · simpa [removeGapColumns, hc, columnsWeight] using
        congrArg (fun x : ℕ => columnWeight weights c + x) ih
    · have hzero : columnWeight weights c = 0 := by
        apply all_gap_column_zero
        intro i
        by_contra hi
        exact hc ⟨i,hi⟩
      simpa [removeGapColumns, hc, columnsWeight, hzero] using ih

/-- Every finite padded-row matrix becomes a legal ordinary column alignment. -/
theorem clean_rows_is_alignment {A : Type*} {q n : ℕ}
    (rows : Fin q → Fin n → Option A) :
    IsColumnAlignment (fun i => decodeRow (rows i))
      (removeGapColumns (rowsToColumns rows)) := by
  refine ⟨remove_gap_columns_nonempty _, ?_⟩
  intro i
  rw [remove_gap_columns_spell, rows_to_columns_spell]

theorem clean_rows_cost {A : Type*} [DecidableEq A] {q n : ℕ}
    (weights : Fin q → ℕ) (rows : Fin q → Fin n → Option A) :
    columnsWeight weights (removeGapColumns (rowsToColumns rows)) =
      weightedCost hamming (List.ofFn fun i => (weights i, rows i)) := by
  rw [remove_gap_columns_weight, rows_to_columns_cost]

/-- The weighted representatives output by compression have an actual column realization. -/
theorem chosen_rows_column_alignment {A : Type*} [DecidableEq A] {n : ℕ}
    (ys : List (ℕ × (Fin n → Option A))) :
    ∃ cs : List (Fin ys.length → Option A),
      IsColumnAlignment (fun i => decodeRow (ys.get i).2) cs ∧
      columnsWeight (fun i => (ys.get i).1) cs = weightedCost hamming ys := by
  let rows : Fin ys.length → Fin n → Option A := fun i => (ys.get i).2
  refine ⟨removeGapColumns (rowsToColumns rows), clean_rows_is_alignment rows, ?_⟩
  rw [clean_rows_cost]
  have he : List.ofFn (fun i : Fin ys.length => ((ys.get i).1, rows i)) = ys := by
    change List.ofFn (fun i => ys.get i) = ys
    exact List.ofFn_get ys
  rw [he]

end NormalizedSP
