import ExactAlignment.Core

open ExactAlignment
open scoped BigOperators

namespace ExactAlignmentChallenge

private def pairFilter {α : Type} : List (Option α × Option α) → List (Option α × Option α)
  | [] => []
  | (none, none) :: cs => pairFilter cs
  | col :: cs => col :: pairFilter cs

private theorem pairFilter_preserves {α : Type} (c : Option α → Option α → ℝ)
    (hgap : c none none = 0) (cs : List (Option α × Option α)) :
    isEdgeAlignment (ungap (cs.map Prod.fst)) (ungap (cs.map Prod.snd)) (pairFilter cs) ∧
      ((pairFilter cs).map fun p => c p.1 p.2).sum = (cs.map fun p => c p.1 p.2).sum := by
  induction cs with
  | nil => simp [isEdgeAlignment, pairFilter, ungap]
  | cons p cs ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨⟨hLeft, hRight, hNonempty⟩, hCost⟩ := ih
    simp only [ungap, List.filterMap_map, Function.comp_def, id_eq] at hLeft hRight
    have hNonempty' (a b : Option α) (h : (a, b) ∈ pairFilter cs) (ha : a = none) : b ≠ none :=
      fun hb => hNonempty (a, b) h (by rw [ha, hb])
    cases a <;> cases b <;>
      simp [isEdgeAlignment, pairFilter, ungap, hgap, hLeft, hRight, hCost] <;> exact hNonempty'

private theorem pairCost_le_columns {α : Type} (c : Option α → Option α → ℝ)
    (hc : ∀ x y, 0 ≤ c x y) (hgap : c none none = 0) (cs : List (Option α × Option α)) :
    pairCost c (ungap (cs.map Prod.fst)) (ungap (cs.map Prod.snd)) ≤
      (cs.map fun p => c p.1 p.2).sum := by
  unfold pairCost
  apply csInf_le
  · use 0
    rintro _ ⟨cols, _, rfl⟩
    exact List.sum_nonneg (by
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact hc _ _)
  · exact ⟨pairFilter cs, (pairFilter_preserves c hgap cs).1,
      (pairFilter_preserves c hgap cs).2.symm⟩

private theorem pairCost_nonnegative {α : Type} (c : Option α → Option α → ℝ)
    (hc : ∀ x y, 0 ≤ c x y) (hgap : c none none = 0) (a b : List α) :
    0 ≤ pairCost c a b := by
  let cs : List (Option α × Option α) := (a.map fun x => (some x, none)) ++
    (b.map fun x => (none, some x))
  have hRows :
      ungap (cs.map Prod.fst) = a ∧ ungap (cs.map Prod.snd) = b := by
    simp only [cs, List.map_append, List.map_map, Function.comp_def, ungap,
      List.filterMap_append, List.filterMap_map]
    simp [List.filterMap_eq_map]
  unfold pairCost
  apply le_csInf
  · exact ⟨((pairFilter cs).map fun p => c p.1 p.2).sum, pairFilter cs,
      by simpa only [hRows.1, hRows.2] using (pairFilter_preserves c hgap cs).1, rfl⟩
  · rintro _ ⟨cols, _, rfl⟩
    exact List.sum_nonneg (by
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact hc _ _)

private theorem matrixCost_by_edge {n : ℕ} {α : Type} (t : ParentTree n)
    (c : Option α → Option α → ℝ) (b : ExactAlignment.Matrix n α) :
    matrixCost t c b =
      ∑ v : Fin n, (b.map fun col => (t.parent v).elim 0 (fun p => c (col p) (col v))).sum := by
  induction b with
  | nil => simp [matrixCost]
  | cons col b ih =>
    change (∑ v : Fin n, (t.parent v).elim 0 (fun p => c (col p) (col v))) +
      matrixCost t c b = _
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem objective_le_matrix {n : ℕ} {α : Type} (t : ParentTree n)
    (c : Option α → Option α → ℝ) (b : ExactAlignment.Matrix n α)
    (hc : ∀ x y, 0 ≤ c x y) (hgap : c none none = 0) :
    objective t c (fun v => ungap (rowAt b v)) ≤ matrixCost t c b := by
  rw [matrixCost_by_edge]
  apply Finset.sum_le_sum
  intro v _
  cases h : t.parent v with
  | none => simp [h]
  | some p =>
    let cs := b.map fun col => (col p, col v)
    simpa only [h, Option.elim_some, cs, rowAt, List.map_map, Function.comp_def] using
      pairCost_le_columns c hc hgap cs

/-- The exact edge-edit optimum is at most the parsimony cost of any fixed alignment. -/
theorem exact_le_static {n : ℕ} {α : Type} [Fintype α] (t : ParentTree n)
    (c : Option α → Option α → ℝ) (observed : Fin n → List α) (a : ExactAlignment.Matrix n α)
    (hc : ∀ x y, 0 ≤ c x y) (hsym : ∀ x y, c x y = c y x)
    (hgap : c none none = 0) (ha : leafMatrix t observed a) :
    exactCost t c observed ≤ staticCost t c a := by
  unfold staticCost
  apply le_csInf
  · exact ⟨matrixCost t c a, a, rfl, fun _ _ => rfl, rfl⟩
  · rintro _ ⟨b, _, hLeaves, rfl⟩
    have hCandidate : exactCost t c observed ≤ objective t c (fun v => ungap (rowAt b v)) := by
      unfold exactCost
      apply csInf_le
      · use 0
        rintro _ ⟨vertex, _, rfl⟩
        apply Finset.sum_nonneg
        intro v _
        cases h : t.parent v with
        | none => simp [h]
        | some p => simpa only [h, Option.elim_some] using
            pairCost_nonnegative c hc hgap (vertex p) (vertex v)
      · refine ⟨fun v => ungap (rowAt b v), ?_, rfl⟩
        intro v hv
        change ungap (rowAt b v) = observed v
        rw [← hLeaves v hv]
        exact ha.1 v hv
    exact hCandidate.trans (objective_le_matrix t c b hc hgap)

private def witnessRow (v : Fin 4) : List Symbol :=
  let rows : Fin 4 → String :=
    !["AACCCGTT----ATGG--CCA", "----AGTT--CCATGGAACCC",
      "--CCAGTTAACCCTGG----A", "GACCCGTT----ATGG--CCA"]
  (rows v).toList.map fun c =>
    if c = 'A' then some DNA.A
    else if c = 'C' then some DNA.C
    else if c = 'G' then some DNA.G
    else if c = 'T' then some DNA.T
    else none

private def tripleWitness : ExactAlignment.Matrix 3 DNA :=
  List.ofFn fun i : Fin 21 => fun v => (witnessRow ⟨v.val, by omega⟩)[i.val]?.join

private def quartetWitness : ExactAlignment.Matrix 4 DNA :=
  List.ofFn fun i : Fin 21 => fun v => (witnessRow v)[i.val]?.join

private theorem tripleWitness_valid : validMSA sequences3 tripleWitness := by
  refine ⟨?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro col h
    have hCol : ∃ i : Fin 21, (fun v : Fin 3 => (witnessRow ⟨v.val, by omega⟩)[i.val]?.join) = col :=
      List.mem_ofFn.mp h
    obtain ⟨i, rfl⟩ := hCol
    fin_cases i <;> decide

private theorem quartetWitness_valid : validMSA sequences4 quartetWitness := by
  refine ⟨?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro col h
    have hCol : ∃ i : Fin 21, (fun v : Fin 4 => (witnessRow v)[i.val]?.join) = col :=
      List.mem_ofFn.mp h
    obtain ⟨i, rfl⟩ := hCol
    fin_cases i <;> decide

/-- The displayed three-tip static witness has the stated alignment and Fitch scores. -/
theorem three_tip_static_witness :
    ∃ a : ExactAlignment.Matrix 3 DNA, validMSA sequences3 a ∧
      sumOfPairs a = 30 ∧ staticScore root3 a = 15 := by
  exact ⟨tripleWitness, tripleWitness_valid, by decide, by decide⟩

/-- The displayed quartet has the stated sum-of-pairs and split-specific Fitch scores. -/
theorem four_tip_static_witness :
    ∃ a : ExactAlignment.Matrix 4 DNA, validMSA sequences4 a ∧
      sumOfPairs a = 51 ∧
      staticScore (.fork (.fork (.tip 0) (.tip 1)) (.fork (.tip 2) (.tip 3))) a = 20 ∧
      staticScore (.fork (.fork (.tip 0) (.tip 2)) (.fork (.tip 1) (.tip 3))) a = 20 ∧
      staticScore bestQuartet a = 16 := by
  exact ⟨quartetWitness, quartetWitness_valid, by decide, by decide, by decide, by decide⟩

private def mergeCost (a b : Finset Symbol) : ℕ := (columnMerge a b).1

private def rowAtEmpty : Profile → List ℕ
  | [] => [0]
  | b :: bs =>
    let row := rowAtEmpty bs
    (mergeCost gapColumn b + row.headD 0) :: row

private def nextCostRow (a : Finset Symbol) : Profile → List ℕ → List ℕ
  | [], previous => [mergeCost a gapColumn + previous.headD 0]
  | b :: bs, previous =>
    let row := nextCostRow a bs previous.tail
    let left := mergeCost a gapColumn + previous.headD 0
    let right := mergeCost gapColumn b + row.headD 0
    let both := mergeCost a b + previous.tail.headD 0
    min left (min right both) :: row

private def costRow : Profile → Profile → List ℕ
  | [], v => rowAtEmpty v
  | a :: u, v => nextCostRow a v (costRow u v)

private def IsMinimum (u v : Profile) (k : ℕ) : Prop :=
  (∃ cols, Trace u v cols ∧ traceCost cols = k) ∧
    ∀ cols, Trace u v cols → k ≤ traceCost cols

private theorem extend_left_score (a : Finset Symbol) {cs : PairColumns} :
    traceCost ((a, gapColumn) :: cs) = mergeCost a gapColumn + traceCost cs := rfl

private theorem extend_right_score (b : Finset Symbol) {cs : PairColumns} :
    traceCost ((gapColumn, b) :: cs) = mergeCost gapColumn b + traceCost cs := rfl

private theorem extend_both_score (a b : Finset Symbol) (cs : PairColumns) :
    traceCost ((a, b) :: cs) = mergeCost a b + traceCost cs := rfl

private theorem min_nil_right (a : Finset Symbol) (u : Profile) {k : ℕ}
    (h : IsMinimum u [] k) :
    IsMinimum (a :: u) [] (mergeCost a gapColumn + k) := by
  obtain ⟨⟨cs, hTrace, hScore⟩, hMin⟩ := h
  refine ⟨⟨(a, gapColumn) :: cs, Trace.left a hTrace, by simp [extend_left_score, hScore]⟩, ?_⟩
  intro cols ht
  cases ht with
  | left a hTrace =>
    rw [extend_left_score]
    exact Nat.add_le_add_left (hMin _ hTrace) _

private theorem min_nil_left (b : Finset Symbol) (v : Profile) {k : ℕ}
    (h : IsMinimum [] v k) :
    IsMinimum [] (b :: v) (mergeCost gapColumn b + k) := by
  obtain ⟨⟨cs, hTrace, hScore⟩, hMin⟩ := h
  refine ⟨⟨(gapColumn, b) :: cs, Trace.right b hTrace, by simp [extend_right_score, hScore]⟩, ?_⟩
  intro cols ht
  cases ht with
  | right b hTrace =>
    rw [extend_right_score]
    exact Nat.add_le_add_left (hMin _ hTrace) _

private theorem min_cons_cons (a b : Finset Symbol) (u v : Profile) {kL kR kB : ℕ}
    (hL : IsMinimum u (b :: v) kL)
    (hR : IsMinimum (a :: u) v kR)
    (hB : IsMinimum u v kB) :
    IsMinimum (a :: u) (b :: v)
      (min (mergeCost a gapColumn + kL) (min (mergeCost gapColumn b + kR) (mergeCost a b + kB))) := by
  have attainedLeft : ∃ cols, Trace (a :: u) (b :: v) cols ∧
      traceCost cols = mergeCost a gapColumn + kL := by
    obtain ⟨cols, hTrace, hScore⟩ := hL.1
    exact ⟨_, Trace.left a hTrace, by rw [extend_left_score, hScore]⟩
  have attainedRight : ∃ cols, Trace (a :: u) (b :: v) cols ∧
      traceCost cols = mergeCost gapColumn b + kR := by
    obtain ⟨cols, hTrace, hScore⟩ := hR.1
    exact ⟨_, Trace.right b hTrace, by rw [extend_right_score, hScore]⟩
  have attainedBoth : ∃ cols, Trace (a :: u) (b :: v) cols ∧
      traceCost cols = mergeCost a b + kB := by
    obtain ⟨cols, hTrace, hScore⟩ := hB.1
    exact ⟨_, Trace.both a b hTrace, by rw [extend_both_score, hScore]⟩
  constructor
  · obtain h | h := min_choice (mergeCost a gapColumn + kL)
        (min (mergeCost gapColumn b + kR) (mergeCost a b + kB))
    · rw [h]
      exact attainedLeft
    · rw [h]
      obtain h | h := min_choice (mergeCost gapColumn b + kR) (mergeCost a b + kB)
      · rw [h]
        exact attainedRight
      · rw [h]
        exact attainedBoth
  · intro cols ht
    cases ht with
    | left a h =>
      rw [extend_left_score]
      exact (min_le_left _ _).trans (Nat.add_le_add_left (hL.2 _ h) _)
    | right b h =>
      rw [extend_right_score]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (Nat.add_le_add_left (hR.2 _ h) _))
    | both a b h =>
      rw [extend_both_score]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (Nat.add_le_add_left (hB.2 _ h) _))

private def RowValid (u : Profile) : Profile → List ℕ → Prop
  | [], row => IsMinimum u [] (row.headD 0)
  | b :: bs, row => IsMinimum u (b :: bs) (row.headD 0) ∧ RowValid u bs row.tail

private theorem rowAtEmpty_valid (v : Profile) : RowValid [] v (rowAtEmpty v) := by
  induction v with
  | nil =>
    refine ⟨⟨[], Trace.done, rfl⟩, ?_⟩
    intro cols ht
    cases ht
    exact le_rfl
  | cons b v ih => exact ⟨min_nil_left b v (by cases v; exact ih; exact ih.1), ih⟩

private theorem rowValid_head (u v : Profile) (row : List ℕ) (h : RowValid u v row) :
    IsMinimum u v (row.headD 0) := by
  cases v with
  | nil => exact h
  | cons b bs => exact h.1

private theorem nextCostRow_valid (a : Finset Symbol) (u v : Profile) (previous : List ℕ)
    (hPrevious : RowValid u v previous) : RowValid (a :: u) v (nextCostRow a v previous) := by
  induction v generalizing previous with
  | nil => exact min_nil_right a u hPrevious
  | cons b bs ih =>
    have hTail := ih previous.tail hPrevious.2
    exact ⟨min_cons_cons a b u bs hPrevious.1
      (rowValid_head (a :: u) bs _ hTail) (rowValid_head u bs _ hPrevious.2), hTail⟩

private theorem costRow_valid (u v : Profile) : RowValid u v (costRow u v) := by
  induction u with
  | nil => exact rowAtEmpty_valid v
  | cons a u ih => exact nextCostRow_valid a u v _ ih

private theorem concrete_pair_minimum (u v : Profile) :
    IsMinimum u v ((costRow u v).headD 0) :=
  rowValid_head u v _ (costRow_valid u v)

/-- Each possible first cherry in the three-tip witness has minimum pair cost nine. -/
theorem three_tip_cherry_minimum (u v : Fin 3) (hne : u ≠ v) :
    let left := singletonProfile (sequences3 u)
    let right := singletonProfile (sequences3 v)
    (∃ cols, Trace left right cols ∧ traceCost cols = 9) ∧
      ∀ cols, Trace left right cols → 9 ≤ traceCost cols := by
  have hValue : (costRow (singletonProfile (sequences3 u))
      (singletonProfile (sequences3 v))).headD 0 = 9 := by
    fin_cases u <;> fin_cases v <;> first | contradiction | decide
  rw [← hValue]
  exact concrete_pair_minimum _ _

private def minCost (u v : Profile) : ℕ := (costRow u v).headD 0

private def addMedian (a b : Finset Symbol) (p : Profile) : Profile :=
  let merged := (columnMerge a b).2
  if merged = gapColumn then p else merged :: p

private theorem traceMedian_cons (a b : Finset Symbol) (cs : PairColumns) :
    traceMedian ((a, b) :: cs) = addMedian a b (traceMedian cs) := by
  simp only [traceMedian, List.map_cons, List.filter_cons, addMedian]
  split <;> simp_all

private def optimalProfilesAux : ℕ → Profile → Profile → List Profile
  | 0, _, _ => []
  | _ + 1, [], [] => [[]]
  | fuel + 1, a :: as, [] => (optimalProfilesAux fuel as []).map (addMedian a gapColumn)
  | fuel + 1, [], b :: bs => (optimalProfilesAux fuel [] bs).map (addMedian gapColumn b)
  | fuel + 1, a :: as, b :: bs =>
    let k := minCost (a :: as) (b :: bs)
    (if mergeCost a gapColumn + minCost as (b :: bs) = k
      then (optimalProfilesAux fuel as (b :: bs)).map (addMedian a gapColumn) else []) ++
    (if mergeCost gapColumn b + minCost (a :: as) bs = k
      then (optimalProfilesAux fuel (a :: as) bs).map (addMedian gapColumn b) else []) ++
    (if mergeCost a b + minCost as bs = k
      then (optimalProfilesAux fuel as bs).map (addMedian a b) else [])

private def optimalProfiles (u v : Profile) : List Profile :=
  optimalProfilesAux (u.length + v.length + 1) u v

private theorem min_unique (u v : Profile) (cs : PairColumns) (h : optimalTrace u v cs) :
    traceCost cs = minCost u v := by
  obtain ⟨⟨c, hc, hEq⟩, hlower⟩ := concrete_pair_minimum u v
  exact le_antisymm (h.2 c hc |>.trans_eq hEq) (hlower _ h.1)

private theorem optimal_tail_left {a : Finset Symbol} {u v : Profile} {cs : PairColumns}
    (h : optimalTrace (a :: u) v ((a, gapColumn) :: cs)) (ht : Trace u v cs) :
    optimalTrace u v cs := by
  refine ⟨ht, fun different hDifferent => ?_⟩
  have hLe := h.2 _ (Trace.left a hDifferent)
  simp only [extend_left_score] at hLe
  omega

private theorem optimal_tail_right {b : Finset Symbol} {u v : Profile} {cs : PairColumns}
    (h : optimalTrace u (b :: v) ((gapColumn, b) :: cs)) (ht : Trace u v cs) :
    optimalTrace u v cs := by
  refine ⟨ht, fun different hDifferent => ?_⟩
  have hLe := h.2 _ (Trace.right b hDifferent)
  simp only [extend_right_score] at hLe
  omega

private theorem optimal_tail_both {a b : Finset Symbol} {u v : Profile} {cs : PairColumns}
    (h : optimalTrace (a :: u) (b :: v) ((a, b) :: cs)) (ht : Trace u v cs) :
    optimalTrace u v cs := by
  refine ⟨ht, fun different hDifferent => ?_⟩
  have hLe := h.2 _ (Trace.both a b hDifferent)
  simp only [extend_both_score] at hLe
  omega

private theorem traceMedian_mem_aux {u v : Profile} {cs : PairColumns}
    (h : Trace u v cs) (ho : optimalTrace u v cs) (fuel : ℕ)
    (hEnough : u.length + v.length < fuel) :
    traceMedian cs ∈ optimalProfilesAux fuel u v := by
  induction h generalizing fuel with
  | done =>
    cases fuel with
    | zero => simp at hEnough
    | succ fuel => simp [traceMedian, optimalProfilesAux]
  | @left us vs cs a h ih =>
    cases fuel with
    | zero => simp at hEnough
    | succ fuel =>
      have hTail := optimal_tail_left ho h
      have hMem := ih hTail fuel (by simp only [List.length_cons] at hEnough; omega)
      cases vs with
      | nil =>
        rw [optimalProfilesAux, traceMedian_cons]
        exact List.mem_map_of_mem hMem
      | cons b vs =>
        have hBranch : mergeCost a gapColumn + minCost us (b :: vs) =
            minCost (a :: us) (b :: vs) := by
          rw [← min_unique _ _ _ hTail, ← extend_left_score]
          exact min_unique _ _ _ ho
        rw [optimalProfilesAux, traceMedian_cons]
        dsimp only
        rw [ite_eq_left hBranch]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hMem))
  | @right us vs cs b h ih =>
    cases fuel with
    | zero => simp at hEnough
    | succ fuel =>
      have hTail := optimal_tail_right ho h
      have hMem := ih hTail fuel (by simp only [List.length_cons] at hEnough; omega)
      cases us with
      | nil =>
        rw [optimalProfilesAux, traceMedian_cons]
        exact List.mem_map_of_mem hMem
      | cons a us =>
        have hBranch : mergeCost gapColumn b + minCost (a :: us) vs =
            minCost (a :: us) (b :: vs) := by
          rw [← min_unique _ _ _ hTail, ← extend_right_score]
          exact min_unique _ _ _ ho
        rw [optimalProfilesAux, traceMedian_cons]
        dsimp only
        rw [ite_eq_left hBranch]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hMem))
  | @both us vs cs a b h ih =>
    cases fuel with
    | zero => simp at hEnough
    | succ fuel =>
      have hTail := optimal_tail_both ho h
      have hMem := ih hTail fuel (by simp only [List.length_cons] at hEnough; omega)
      have hBranch : mergeCost a b + minCost us vs = minCost (a :: us) (b :: vs) := by
        rw [← min_unique _ _ _ hTail, ← extend_both_score]
        exact min_unique _ _ _ ho
      rw [optimalProfilesAux, traceMedian_cons]
      dsimp only
      rw [ite_eq_left hBranch]
      exact List.mem_append_right _ (List.mem_map_of_mem hMem)

private theorem traceMedian_mem {u v : Profile} {cs : PairColumns}
    (h : Trace u v cs) (ho : optimalTrace u v cs) :
    traceMedian cs ∈ optimalProfiles u v :=
  traceMedian_mem_aux h ho _ (Nat.lt_succ_self _)

private def leaf3 (u : Fin 3) : Profile := singletonProfile (sequences3 u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem three_tip_root_costs (u v w : Fin 3)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∀ p ∈ optimalProfiles (leaf3 u) (leaf3 v),
      minCost p (leaf3 w) = 7 ∧ minCost (leaf3 w) p = 7 := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> first | contradiction | decide

private theorem optimal_of_min (u v : Profile) (cs : PairColumns) (hTrace : Trace u v cs)
    (hCost : traceCost cs = minCost u v) : optimalTrace u v cs :=
  ⟨hTrace, fun o h => hCost ▸ (concrete_pair_minimum u v).2 o h⟩

private theorem cherry_characterization {n : ℕ} (s : Fin n → List DNA) (u v : Fin n)
    (p : Profile) (k : ℕ) (h : DownPass s (.fork (.tip u) (.tip v)) p k) :
    ∃ cols, optimalTrace (singletonProfile (s u)) (singletonProfile (s v)) cols ∧
      p = traceMedian cols ∧ k = traceCost cols := by
  cases h with
  | fork h₁ h₂ h₃ =>
    cases h₁
    cases h₂
    exact ⟨_, h₃, rfl, by simp⟩

private theorem cherry_optimal_exists (u v : Profile) : ∃ cols, optimalTrace u v cols := by
  obtain ⟨cs, hTrace, hCost⟩ := (concrete_pair_minimum u v).1
  exact ⟨cs, optimal_of_min u v cs hTrace hCost⟩

/-- The three-tip down-pass score for either root orientation of any selected cherry. -/
theorem three_tip_cherry_downpass (u v w : Fin 3)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let cherry := TaxonTree.fork (.tip u) (.tip v)
    ((∃ p, DownPass sequences3 (.fork cherry (.tip w)) p 16) ∧
      ∀ p k, DownPass sequences3 (.fork cherry (.tip w)) p k → k = 16) ∧
    ((∃ p, DownPass sequences3 (.fork (.tip w) cherry) p 16) ∧
      ∀ p k, DownPass sequences3 (.fork (.tip w) cherry) p k → k = 16) := by
  let cherry := TaxonTree.fork (.tip u) (.tip v)
  have hK : minCost (leaf3 u) (leaf3 v) = 9 := by
    obtain ⟨cs, hTrace, hScore⟩ := (three_tip_cherry_minimum u v huv).1
    obtain ⟨⟨cs', hTrace', hScore'⟩, hMin⟩ := concrete_pair_minimum (leaf3 u) (leaf3 v)
    exact le_antisymm ((hMin cs hTrace).trans_eq hScore)
      ((three_tip_cherry_minimum u v huv).2 cs' hTrace' |>.trans_eq hScore')
  have hCherry p k (h : DownPass sequences3 cherry p k) :
      k = 9 ∧ minCost p (leaf3 w) = 7 ∧ minCost (leaf3 w) p = 7 := by
    obtain ⟨cols, hOpt, rfl, rfl⟩ := cherry_characterization sequences3 u v p k h
    exact ⟨(min_unique _ _ _ hOpt).trans hK,
      three_tip_root_costs u v w huv huw hvw _ (traceMedian_mem hOpt.1 hOpt)⟩
  obtain ⟨cc, hcc⟩ := cherry_optimal_exists (leaf3 u) (leaf3 v)
  have hCh : DownPass sequences3 cherry (traceMedian cc) (traceCost cc) :=
    by simpa using (DownPass.fork (.tip u) (.tip v) hcc :
      DownPass sequences3 cherry (traceMedian cc) (0 + 0 + traceCost cc))
  have ⟨hccCost, hRootL, hRootR⟩ := hCherry _ _ hCh
  obtain ⟨c₁, h₁⟩ := cherry_optimal_exists (traceMedian cc) (leaf3 w)
  obtain ⟨c₂, h₂⟩ := cherry_optimal_exists (leaf3 w) (traceMedian cc)
  refine ⟨⟨⟨traceMedian c₁, ?_⟩, ?_⟩, ⟨⟨traceMedian c₂, ?_⟩, ?_⟩⟩
  · convert DownPass.fork hCh (DownPass.tip w) h₁ using 1
    rw [hccCost, min_unique _ _ _ h₁, hRootL]
  · intro p k hk
    cases hk with
    | fork hl hr ho =>
      cases hr
      obtain ⟨hy, hRoot, _⟩ := hCherry _ _ hl
      simp only [leaf3] at hRoot
      rw [hy, min_unique _ _ _ ho, hRoot]
  · convert DownPass.fork (DownPass.tip w) hCh h₂ using 1
    rw [hccCost, min_unique _ _ _ h₂, hRootR]
  · intro p k hk
    cases hk with
    | fork hl hr ho =>
      cases hl
      obtain ⟨hy, _, hRoot⟩ := hCherry _ _ hr
      simp only [leaf3] at hRoot
      rw [hy, min_unique _ _ _ ho, hRoot]

private theorem tipCount_pos {n : ℕ} (t : TaxonTree n) : 0 < (tipLabels t).length := by
  induction t with
  | tip v => simp [tipLabels]
  | fork l r hl hr =>
    simp only [tipLabels, List.length_append]
    omega

private theorem leaf_of_tipCount_one {n : ℕ} (t : TaxonTree n) (h : (tipLabels t).length = 1) :
    ∃ a, t = .tip a := by
  cases t with
  | tip a => exact ⟨a, rfl⟩
  | fork l r =>
    have hl := tipCount_pos l
    have hr := tipCount_pos r
    simp only [tipLabels, List.length_append] at h
    omega

private theorem cherry_of_tipCount_two {n : ℕ} (t : TaxonTree n) (h : (tipLabels t).length = 2) :
    ∃ a b, t = .fork (.tip a) (.tip b) := by
  cases t with
  | tip a => simp [tipLabels] at h
  | fork l r =>
    have hl := tipCount_pos l
    have hr := tipCount_pos r
    simp only [tipLabels, List.length_append] at h
    obtain ⟨a, rfl⟩ := leaf_of_tipCount_one l (by omega)
    obtain ⟨b, rfl⟩ := leaf_of_tipCount_one r (by omega)
    exact ⟨a, b, rfl⟩

/-- Every rooted binary tree using the three tips has score sixteen for all locally optimal traces. -/
theorem three_tip_downpass (t : TaxonTree 3) (ht : usesAllLabels t) :
    (∃ p, DownPass sequences3 t p 16) ∧
      ∀ p k, DownPass sequences3 t p k → k = 16 := by
  have hSize : (tipLabels t).length = 3 := by
    rw [← List.toFinset_card_of_nodup ht.1, ht.2, Finset.card_univ, Fintype.card_fin]
  have hDistinct := ht.1
  cases t with
  | tip a => simp [tipLabels] at hSize
  | fork l r =>
    have hl := tipCount_pos l
    have hr := tipCount_pos r
    simp only [tipLabels, List.length_append] at hSize
    by_cases hLeft : (tipLabels l).length = 1
    · obtain ⟨a, rfl⟩ := leaf_of_tipCount_one l hLeft
      obtain ⟨b, c, rfl⟩ := cherry_of_tipCount_two r (by omega)
      change ([a, b, c] : List (Fin 3)).Nodup at hDistinct
      simp [List.nodup_cons] at hDistinct
      exact (three_tip_cherry_downpass b c a hDistinct.2 (Ne.symm hDistinct.1.1) (Ne.symm hDistinct.1.2)).2
    · obtain ⟨a, b, rfl⟩ := cherry_of_tipCount_two l (by omega)
      obtain ⟨c, rfl⟩ := leaf_of_tipCount_one r (by omega)
      change ([a, b, c] : List (Fin 3)).Nodup at hDistinct
      simp [List.nodup_cons] at hDistinct
      exact (three_tip_cherry_downpass a b c hDistinct.1.1 hDistinct.1.2 hDistinct.2).1

private def leaf4 (u : Fin 4) : Profile := singletonProfile (sequences4 u)

private theorem merge_symm (u v : Finset Symbol) : columnMerge u v = columnMerge v u := by
  unfold columnMerge
  rw [Finset.inter_comm u v, Finset.union_comm u v]

private theorem trace_swap {u v : Profile} {cols : PairColumns} (h : Trace u v cols) :
    Trace v u (cols.map Prod.swap) := by
  induction h with
  | done => exact Trace.done
  | left u h ih => exact Trace.right u ih
  | right v h ih => exact Trace.left v ih
  | both u v h ih => exact Trace.both v u ih

private theorem traceCost_swap (cols : PairColumns) : traceCost (cols.map Prod.swap) = traceCost cols := by
  unfold traceCost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact congrArg Prod.fst (merge_symm p.2 p.1)

private theorem traceMedian_swap (cols : PairColumns) :
    traceMedian (cols.map Prod.swap) = traceMedian cols := by
  unfold traceMedian
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact congrArg Prod.snd (merge_symm p.2 p.1)

private theorem downPass_swap {n : ℕ} {s : Fin n → List DNA} {l r : TaxonTree n} {p : Profile} {k : ℕ}
    (h : DownPass s (.fork l r) p k) : DownPass s (.fork r l) p k := by
  cases h with
  | @fork l r u v x y cols hl hr ho =>
    have hRev : optimalTrace v u (cols.map Prod.swap) := by
      refine ⟨trace_swap ho.1, fun c hc => ?_⟩
      rw [traceCost_swap, ← traceCost_swap c]
      exact ho.2 _ (trace_swap hc)
    have hNew := DownPass.fork hr hl hRev
    rwa [traceCost_swap, traceMedian_swap, Nat.add_comm y x] at hNew

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem four_tip_balanced_check (a b c d : Fin 4) (hdist : ([a, b, c, d] : List (Fin 4)).Nodup) :
    ∀ p ∈ optimalProfiles (leaf4 a) (leaf4 b), ∀ q ∈ optimalProfiles (leaf4 c) (leaf4 d),
      17 ≤ minCost (leaf4 a) (leaf4 b) + minCost (leaf4 c) (leaf4 d) + minCost p q := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | (exfalso; revert hdist; decide) | decide

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
private theorem four_tip_caterpillar_check (a b c d : Fin 4) (hdist : ([a, b, c, d] : List (Fin 4)).Nodup) :
    ∀ p ∈ optimalProfiles (leaf4 c) (leaf4 d), ∀ q ∈ optimalProfiles (leaf4 b) p,
      17 ≤ minCost (leaf4 c) (leaf4 d) + minCost (leaf4 b) p + minCost (leaf4 a) q := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | (exfalso; revert hdist; decide) | decide

private theorem four_tip_balanced_lower (a b c d : Fin 4) (hdist : ([a, b, c, d] : List (Fin 4)).Nodup)
    (out : Profile) (k : ℕ)
    (h : DownPass sequences4 (.fork (.fork (.tip a) (.tip b)) (.fork (.tip c) (.tip d))) out k) :
    17 ≤ k := by
  cases h with
  | fork hl hr ho =>
    obtain ⟨colsL, hOptL, rfl, rfl⟩ := cherry_characterization sequences4 a b _ _ hl
    obtain ⟨colsR, hOptR, rfl, rfl⟩ := cherry_characterization sequences4 c d _ _ hr
    rw [min_unique _ _ _ hOptL, min_unique _ _ _ hOptR, min_unique _ _ _ ho]
    exact four_tip_balanced_check a b c d hdist _ (traceMedian_mem hOptL.1 hOptL)
      _ (traceMedian_mem hOptR.1 hOptR)

private theorem canonical_caterpillar_lower (a b c d : Fin 4)
    (hdist : ([a, b, c, d] : List (Fin 4)).Nodup) (out : Profile) (k : ℕ)
    (h : DownPass sequences4 (.fork (.tip a) (.fork (.tip b) (.fork (.tip c) (.tip d)))) out k) :
    17 ≤ k := by
  cases h with
  | fork ha hB hRoot =>
    cases ha
    cases hB with
    | fork hb hC hMid =>
      cases hb
      obtain ⟨cc, hOptC, rfl, rfl⟩ := cherry_characterization sequences4 c d _ _ hC
      rw [min_unique _ _ _ hOptC, min_unique _ _ _ hMid, min_unique _ _ _ hRoot]
      simp only [Nat.zero_add]
      exact four_tip_caterpillar_check a b c d hdist _ (traceMedian_mem hOptC.1 hOptC)
        _ (traceMedian_mem hMid.1 hMid)

private theorem internal_swap {n : ℕ} {s : Fin n → List DNA} {a b c : TaxonTree n} {p : Profile} {k : ℕ}
    (h : DownPass s (.fork a (.fork b c)) p k) : DownPass s (.fork a (.fork c b)) p k := by
  cases h with
  | fork h₁ h₂ ho => exact DownPass.fork h₁ (downPass_swap h₂) ho

private theorem four_tip_caterpillar_lower (a : Fin 4) (t : TaxonTree 4)
    (hSize : (tipLabels t).length = 3)
    (hLabels : (tipLabels (.fork (.tip a) t)).Nodup)
    (p : Profile) (k : ℕ) (h : DownPass sequences4 (.fork (.tip a) t) p k) : 17 ≤ k := by
  cases t with
  | tip b => simp [tipLabels] at hSize
  | fork l r =>
    have hL := tipCount_pos l
    have hR := tipCount_pos r
    simp only [tipLabels, List.length_append] at hSize
    by_cases hOne : (tipLabels l).length = 1
    · obtain ⟨b, rfl⟩ := leaf_of_tipCount_one l hOne
      obtain ⟨c, d, rfl⟩ := cherry_of_tipCount_two r (by omega)
      exact canonical_caterpillar_lower a b c d hLabels p k h
    · obtain ⟨c, d, rfl⟩ := cherry_of_tipCount_two l (by omega)
      obtain ⟨b, rfl⟩ := leaf_of_tipCount_one r (by omega)
      change ([a, c, d, b] : List (Fin 4)).Nodup at hLabels
      have hp : ([a, c, d, b] : List (Fin 4)).Perm [a, b, c, d] := by
        exact List.Perm.cons a ((List.Perm.cons c (List.Perm.swap b d [])).trans
          (List.Perm.swap b c [d]))
      exact canonical_caterpillar_lower a b c d (hp.nodup hLabels) p k (internal_swap h)

/-- All edge-rootings of all quartet networks have down-pass score at least seventeen. -/
theorem four_tip_downpass_lower (t : TaxonTree 4) (ht : usesAllLabels t)
    (p : Profile) (k : ℕ) (h : DownPass sequences4 t p k) : 17 ≤ k := by
  have hSize : (tipLabels t).length = 4 := by
    rw [← List.toFinset_card_of_nodup ht.1, ht.2, Finset.card_univ, Fintype.card_fin]
  have hd := ht.1
  cases t with
  | tip a => simp [tipLabels] at hSize
  | fork l r =>
    have hl := tipCount_pos l
    have hr := tipCount_pos r
    simp only [tipLabels, List.length_append] at hSize
    by_cases hL : (tipLabels l).length = 1
    · obtain ⟨a, rfl⟩ := leaf_of_tipCount_one l hL
      exact four_tip_caterpillar_lower a r (by omega) hd p k h
    · by_cases hR : (tipLabels r).length = 1
      · obtain ⟨a, rfl⟩ := leaf_of_tipCount_one r hR
        have hPerm := List.perm_append_comm (l₁ := tipLabels l) (l₂ := [a])
        exact four_tip_caterpillar_lower a l (by omega) (hPerm.nodup hd) p k (downPass_swap h)
      · obtain ⟨a, b, rfl⟩ := cherry_of_tipCount_two l (by omega)
        obtain ⟨c, d, rfl⟩ := cherry_of_tipCount_two r (by omega)
        exact four_tip_balanced_lower a b c d hd p k h

end ExactAlignmentChallenge
