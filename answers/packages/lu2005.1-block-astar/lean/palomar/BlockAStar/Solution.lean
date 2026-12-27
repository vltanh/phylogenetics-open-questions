module

public import BlockAStar.Defs

public section

namespace BlockAStar

open scoped BigOperators

variable {k : ℕ} {α : Type}

/-- The prefix and suffix witnesses can be stitched at any coordinate in the corridor. -/
theorem corridor_iff [DecidableEq α] (m : Model k α) (phase : ℕ) (hphase : phase ≤ m.bands.length)
    (lo hi p : Position k) (hlo : LowerEnds m phase lo) (hhi : UpperStarts m phase hi) :
    InCorridor m phase p ↔ ∀ i, lo i ≤ p i ∧ p i ≤ hi i := by
  constructor
  · intro feasible i
    obtain ⟨length, starts, placement, before, after⟩ := feasible.2 i
    exact ⟨(hlo i).2 ⟨length, starts, placement, before⟩,
      (hhi i).2 ⟨length, starts, placement, after⟩⟩
  · intro bounds
    refine ⟨hphase, fun i => ?_⟩
    obtain ⟨_, earlier, before, hbefore⟩ := (hlo i).1
    obtain ⟨length, later, after, hafter⟩ := (hhi i).1
    let starts (j : ℕ) := if j < phase then earlier j else later j
    refine ⟨(bounds i).2.trans length, starts, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro j hj
      by_cases side : j < phase
      · simpa [starts, side] using before.1 j hj
      · simpa [starts, side] using after.1 j hj
    · intro j hj
      by_cases prev : j < phase
      · by_cases next : j + 1 < phase
        · simpa [starts, prev, next] using before.2 j hj
        · simp only [starts, ite_eq_left prev, ite_eq_right next]
          exact (hbefore j prev).trans ((bounds i).1.trans
            ((bounds i).2.trans (hafter (j + 1) (by omega) hj)))
      · have next : ¬ j + 1 < phase := by omega
        simpa [starts, prev, next] using after.2 j hj
    · intro j hj
      simpa [starts, hj] using (hbefore j hj).trans (bounds i).1
    · intro j side hj
      have h : ¬ j < phase := by omega
      simpa [starts, h] using (bounds i).2.trans (hafter j side hj)

private theorem counter_fold (cols : List (Column k α)) (i : Fin k) (clock : ℕ × ℕ) :
    (cols.foldl (residueTime i) clock).1 = clock.1 + cols.length := by
  induction cols generalizing clock with
  | nil => simp
  | cons col cols ih =>
    simp only [List.foldl_cons, ih, residueTime, List.length_cons]
    omega

private theorem lastResidue_snoc (cols : List (Column k α)) (col : Column k α) (i : Fin k) :
    lastResidue (cols ++ [col]) i =
      if (col i).isSome then cols.length + 1 else lastResidue cols i := by
  simp [lastResidue, List.foldl_append, residueTime, counter_fold]

private theorem lastResidue_le (cols : List (Column k α)) (i : Fin k) :
    lastResidue cols i ≤ cols.length := by
  induction cols using List.reverseRecOn with
  | nil => simp [lastResidue]
  | append_singleton cols col ih =>
    rw [lastResidue_snoc]
    simp only [List.length_append, List.length_singleton]
    split <;> omega

theorem last_residue_mode (cols : List (Column k α)) (i h : Fin k) :
    mode (lastResidue cols i) (lastResidue cols h) = lastPairMode cols i h := by
  induction cols using List.reverseRecOn with
  | nil => rfl
  | append_singleton cols col ih =>
    rw [lastResidue_snoc, lastResidue_snoc]
    change _ = List.foldl _ _ (cols ++ [col])
    rw [List.foldl_append]
    change _ = updateMode (lastPairMode cols i h) (col i) (col h)
    have hi := lastResidue_le cols i
    have hh := lastResidue_le cols h
    cases li : col i <;> cases rh : col h
    · simpa [li, rh, updateMode] using ih
    · have cmp : lastResidue cols i < cols.length + 1 := by omega
      simp [updateMode, mode, cmp, cmp.not_gt]
    · have cmp : lastResidue cols h < cols.length + 1 := by omega
      simp [updateMode, mode, cmp]
    · simp [updateMode, mode]

private theorem ordinal_lt {raw : Shape k} {i h : Fin k} (lt : raw i < raw h) :
    ordinalShape raw i < ordinalShape raw h := by
  unfold ordinalShape
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro r hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1,
      (Finset.mem_filter.mp hr).2.2.trans lt.le⟩
  · intro eq
    have included : raw h ∈ (Finset.univ.image raw).filter (fun r => 0 < r ∧ r ≤ raw h) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩,
        by omega, le_rfl⟩
    rw [← eq] at included
    exact (not_le_of_gt lt) (Finset.mem_filter.mp included).2.2

theorem ordinal_shape_mode (raw : Shape k) (i h : Fin k) :
    mode (ordinalShape raw i) (ordinalShape raw h) = mode (raw i) (raw h) := by
  rcases lt_trichotomy (raw i) (raw h) with less | equal | greater
  · have compact := ordinal_lt less
    simp [mode, less, less.not_gt, compact, compact.not_gt]
  · have compact : ordinalShape raw i = ordinalShape raw h := by simp [ordinalShape, equal]
    simp [mode, equal, compact]
  · simp [mode, greater, ordinal_lt greater]

/-- Pair modes depend on which rows advance and the old relative order. -/
theorem next_shape_pair_mode (shape : Shape k) (advance : Finset (Fin k)) (i h : Fin k) :
    mode (nextShape shape advance i) (nextShape shape advance h) =
      if i ∈ advance then
        if h ∈ advance then .equal else .left
      else if h ∈ advance then .right else mode (shape i) (shape h) := by
  unfold nextShape
  rw [ordinal_shape_mode]
  have newer (j : Fin k) : shape j < 1 + Finset.univ.sup shape := by
    have h := Finset.le_sup (f := shape) (Finset.mem_univ j)
    omega
  by_cases left : i ∈ advance <;> by_cases right : h ∈ advance <;>
    simp [left, right, mode, newer, (newer i).not_gt]

/-- The projected two-row state uses the canonical representative of its current mode. -/
theorem canonical_pair_mode (s : State k) (i h : Fin k) :
    mode ((pairState s i h).shape 0) ((pairState s i h).shape 1) =
      mode (s.shape i) (s.shape h) := by
  change mode (canonicalPairShape (mode (s.shape i) (s.shape h)) 0)
    (canonicalPairShape (mode (s.shape i) (s.shape h)) 1) = _
  generalize mode (s.shape i) (s.shape h) = currentMode
  cases currentMode <;> decide

/-- Only the projected last-column mode crosses the boundary between two column lists. -/
theorem pair_score_append (m : Model k α) (i h : Fin k) (incoming : Mode)
    (left right : List (Column k α)) :
    pairScore m i h incoming (left ++ right) =
      pairScore m i h incoming left +
        pairScore m i h (left.foldl (fun md c => updateMode md (c i) (c h)) incoming) right := by
  induction left generalizing incoming with
  | nil => simp [pairScore]
  | cons c cs ih =>
    cases ci : c i <;> cases ch : c h <;>
      simp [List.cons_append, pairScore, ci, ch, updateMode, ih, add_assoc]

/-- A nonempty gapless band resets both rows' pair mode. -/
theorem gapless_band_resets (cols : List (Column k α)) (i h : Fin k) (incoming : Mode)
    (nonempty : cols ≠ []) (gapless : ∀ c ∈ cols, (c i).isSome ∧ (c h).isSome) :
    cols.foldl (fun md c => updateMode md (c i) (c h)) incoming = .equal := by
  induction cols using List.reverseRecOn with
  | nil => simp at nonempty
  | append_singleton cols c ih =>
    obtain ⟨hi, hh⟩ := gapless c (by simp)
    rw [List.foldl_append]
    cases li : c i <;> cases rh : c h <;> simp_all [updateMode]

private theorem succ_le_two_pow (w : ℕ) : w + 1 ≤ 2 ^ w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ]
    omega

/-- The coordinate and rank budget is bounded by the sum of corridor widths. -/
theorem layer_capacity (width : Position k) :
    let r := ∑ i, width i
    let active := (Finset.univ.filter fun i => 0 < width i).card
    (∏ i, (width i + 1)) * (active + 1) ^ active ≤ 2 ^ r * (r + 1) ^ r := by
  let r := ∑ i, width i
  let active := (Finset.univ.filter fun i => 0 < width i).card
  change (∏ i, (width i + 1)) * (active + 1) ^ active ≤ 2 ^ r * (r + 1) ^ r
  have count : active ≤ r := by
    calc
      active = ∑ i : Fin k, if 0 < width i then 1 else 0 := by
        simp [active]
      _ ≤ ∑ i : Fin k, width i := Finset.sum_le_sum fun i _ => by split <;> omega
  apply Nat.mul_le_mul
  · calc
      (∏ i, (width i + 1)) ≤ ∏ i, 2 ^ width i :=
        Finset.prod_le_prod fun i _ => succ_le_two_pow (width i)
      _ = 2 ^ r := by simp [r, Finset.prod_pow_eq_pow_sum]
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) _).trans
      (Nat.pow_le_pow_right (by omega) count)

/-- The pair Bellman inequalities add to give a consistent potential. -/
theorem pair_bound_consistent
    (pairCost source target : Fin k → Fin k → ℚ)
    (bellman : ∀ i h, i < h → source i h ≤ pairCost i h + target i h) :
    (∑ i, ∑ h, if i < h then source i h else 0) ≤
      (∑ i, ∑ h, if i < h then pairCost i h else 0) +
      (∑ i, ∑ h, if i < h then target i h else 0) := by
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro h _
  by_cases ih : i < h
  · simpa [ih] using bellman i h ih
  · simp [ih]

/-- A consistent potential with terminal value zero bounds the cost of the path. -/
theorem pair_bound_admissible (cost potential : ℕ → ℚ) (length : ℕ)
    (consistent : ∀ i < length, potential i ≤ cost i + potential (i + 1))
    (terminal : potential length = 0) :
    potential 0 ≤ ∑ i ∈ Finset.range length, cost i := by
  have remaining (j : ℕ) (hj : j ≤ length) :
      potential 0 ≤ (∑ i ∈ Finset.range j, cost i) + potential j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have prefixBound := ih (Nat.le_of_succ_le hj)
      have step := consistent j (by omega)
      linarith
  simpa [terminal] using remaining length le_rfl

/-- Least pair completion costs increase when the feasible suffix families are restricted. -/
theorem pair_bound_dominates
    (free constrained : Fin k → Fin k → Set ℚ)
    (freeCost constrainedCost : Fin k → Fin k → ℚ)
    (freeLeast : ∀ i h, i < h → IsLeast (free i h) (freeCost i h))
    (constrainedLeast : ∀ i h, i < h → IsLeast (constrained i h) (constrainedCost i h))
    (subset : ∀ i h, i < h → constrained i h ⊆ free i h) :
    (∑ i, ∑ h, if i < h then freeCost i h else 0) ≤
    ∑ i, ∑ h, if i < h then constrainedCost i h else 0 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro h _
  by_cases ih : i < h
  · simpa [ih] using (freeLeast i h ih).2 (subset i h ih (constrainedLeast i h ih).1)
  · simp [ih]

/-- Reweighting an edge by a consistent potential gives a nonnegative cost. -/
theorem reduced_edge_nonnegative {cost source target : ℚ}
    (consistent : source ≤ cost + target) :
    0 ≤ cost + target - source := by
  exact sub_nonneg.mpr consistent

end BlockAStar
