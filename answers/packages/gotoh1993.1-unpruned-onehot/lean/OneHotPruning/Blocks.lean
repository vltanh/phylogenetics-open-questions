import OneHotPruning.OneHot

namespace OneHotPruning

/-- Each of the three finite blocks is an actual allowed path with exactly the listed times. -/
theorem block_data (c : Fin 3) :
    allowed (block c) ∧ (block c).getLast? = some Move.D ∧
    consumesA (block c) = 3 ∧ consumesB (block c) = 3 ∧
    timesA (block c) = List.ofFn (localA c) ∧
    timesB (block c) = List.ofFn (localB c) := by
  fin_cases c <;> simp [allowed, block] <;> decide

private theorem local_positive : ∀ c j : Fin 3,
    0 < localA c j ∧ 0 < localB c j := by decide

private theorem local_bounded : ∀ c j : Fin 3,
    localA c j ≤ width c ∧ localB c j ≤ width c := by decide

private theorem local_increasing : ∀ c i j : Fin 3, i < j →
    localA c i < localA c j ∧ localB c i < localB c j := by decide

/-- Every local time is occupied: no all-gap output column was inserted. -/
theorem block_dense : ∀ c : Fin 3, ∀ t : Fin 5,
    0 < t.val → t.val ≤ width c →
      (∃ j : Fin 3, localA c j = t.val) ∨ (∃ j : Fin 3, localB c j = t.val) := by decide

private theorem local_decode : ∀ c d : Fin 3,
    ((localB c 0 ≤ localA c 0) ↔ (localB d 0 ≤ localA d 0)) →
    ((localA c 0 ≤ localB c 0) ↔ (localA d 0 ≤ localB d 0)) → c = d := by decide

/-- Distinct choices are recoverable from actual pairwise gap-state comparisons. -/
theorem blockSignature_injective (k : ℕ) :
    Function.Injective (fun x : Fin k → Fin 3 => blockSignature x) := by
  classical
  intro x y h
  funext b
  let q : (Fin k × Fin 3) × (Fin k × Fin 3) := ((b, 0), (b, 0))
  have inLo (z : Fin k → Fin 3) :
      q ∈ (blockSignature z).lo ↔ localB (z b) 0 ≤ localA (z b) 0 := by
    unfold blockSignature timeSignature
    rw [Finset.mem_filter]
    simp [q, stampA, stampB]
  have inHi (z : Fin k → Fin 3) :
      q ∈ (blockSignature z).hi ↔ localA (z b) 0 ≤ localB (z b) 0 := by
    unfold blockSignature timeSignature
    rw [Finset.mem_filter]
    simp [q, stampA, stampB]
  apply local_decode
  · exact (inLo x).symm.trans ((iff_of_eq (congrArg (fun s => q ∈ s.lo) h)).trans (inLo y))
  · exact (inHi x).symm.trans ((iff_of_eq (congrArg (fun s => q ∈ s.hi) h)).trans (inHi y))

/-- The ternary construction gives 3^k distinct signatures at a (3k,3k) cell. -/
theorem blockFamily_card (k : ℕ) : (blockFamily k).card = 3 ^ k := by
  classical
  unfold blockFamily
  rw [Finset.card_image_of_injective _ (blockSignature_injective k)]
  simp

theorem stamp_positive {k : ℕ} (x : Fin k → Fin 3) :
    (∀ p, 0 < stampA x p) ∧ (∀ p, 0 < stampB x p) := by
  constructor
  · intro p
    have h := (local_positive (x p.1) p.2).1
    dsimp [stampA]
    omega
  · intro p
    have h := (local_positive (x p.1) p.2).2
    dsimp [stampB]
    omega

private theorem offset_separation {k : ℕ} (x : Fin k → Fin 3)
    (b c : Fin k) (hbc : b < c) : offset x b + width (x b) ≤ offset x c := by
  classical
  have hnot : b ∉ Finset.univ.filter (fun i : Fin k => i < b) := by simp
  have hsub : insert b (Finset.univ.filter (fun i : Fin k => i < b)) ⊆
      Finset.univ.filter (fun i : Fin k => i < c) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with rfl | hi
    · exact hbc
    · exact lt_trans hi hbc
  calc
    offset x b + width (x b) =
        ∑ i ∈ insert b (Finset.univ.filter (fun i : Fin k => i < b)), width (x i) := by
      rw [Finset.sum_insert hnot]
      simp [offset, Nat.add_comm]
    _ ≤ offset x c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i _ _
      exact Nat.zero_le _

/-- All rows in an earlier block precede all rows in a later block on both sides. -/
theorem block_separation {k : ℕ} (x : Fin k → Fin 3)
    (b c : Fin k) (hbc : b < c) (i j : Fin 3) :
    stampA x (b, i) < stampA x (c, j) ∧
    stampA x (b, i) < stampB x (c, j) ∧
    stampB x (b, i) < stampA x (c, j) ∧
    stampB x (b, i) < stampB x (c, j) := by
  have hs := offset_separation x b c hbc
  have hb := local_bounded (x b) i
  have hc := local_positive (x c) j
  dsimp [stampA, stampB]
  omega

/-- Within each block, the original row/column order is preserved. -/
theorem block_internal_order {k : ℕ} (x : Fin k → Fin 3)
    (b : Fin k) (i j : Fin 3) (hij : i < j) :
    stampA x (b, i) < stampA x (b, j) ∧
    stampB x (b, i) < stampB x (b, j) := by
  have h := local_increasing (x b) i j hij
  dsimp [stampA, stampB]
  omega

private theorem allowed_prepend_block (c : Fin 3) {p : List Move} (hp : allowed p) :
    allowed (block c ++ p) := by
  unfold allowed at hp ⊢
  apply List.IsChain.append (block_data c).1 hp
  intro a ha b _
  rw [(block_data c).2.1] at ha
  have : a = Move.D := by simpa using ha.symm
  subst a
  simp

/-- Arbitrarily many blocks concatenate to a path allowed by Gotoh's original recurrence. -/
theorem trace_allowed {k : ℕ} (x : Fin k → Fin 3) : allowed (trace x) := by
  unfold trace
  generalize List.ofFn x = cs
  induction cs with
  | nil => simp [allowed]
  | cons c cs ih =>
      simpa only [List.flatMap_cons] using allowed_prepend_block c ih

/-- Exactly 3k input columns from each side are consumed. -/
theorem trace_consumption {k : ℕ} (x : Fin k → Fin 3) :
    consumesA (trace x) = 3 * k ∧ consumesB (trace x) = 3 * k := by
  have aux : ∀ cs : List (Fin 3),
      consumesA (cs.flatMap block) = 3 * cs.length ∧
      consumesB (cs.flatMap block) = 3 * cs.length := by
    intro cs
    induction cs with
    | nil => simp [consumesA, consumesB]
    | cons c cs ih =>
        have hc := block_data c
        simp only [List.flatMap_cons, List.length_cons]
        simp only [consumesA, consumesB, List.count_append] at ih hc ⊢
        omega
  simpa [trace] using aux (List.ofFn x)

/-- Fixed rational scoring constants apply to every member of the family. -/
theorem block_score (k : ℕ) (x : Fin k → Fin 3) :
    crossCost 1 2 1 (stampA x) (stampB x) =
      dScore (7 * ((3 * k) * (3 * k) : ℕ)) 1 (blockSignature x) := by
  have ha := (stamp_positive x).1
  have hb := (stamp_positive x).2
  rw [cross_cost_identity, nodeBase_complete 1 2 1 _ _
    (fun p => Nat.ne_of_gt (ha p)) (fun p => Nat.ne_of_gt (hb p))]
  norm_num [blockSignature, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm]

/-- Moving the starting clock shifts every parsed letter time equally. -/
theorem timesFrom_add (skip : Move) (p : List Move) (a b : ℕ) :
    timesFrom skip (a + b) p = (timesFrom skip a p).map (fun t => b + t) := by
  induction p generalizing a with
  | nil => simp [timesFrom]
  | cons m p ih =>
      simp only [timesFrom]
      rw [show a + b + 1 = (a + 1) + b by omega, ih]
      split_ifs <;> simp [Nat.add_comm]

/-- Literal parser composition; gap-only moves still advance the clock. -/
theorem timesFrom_append (skip : Move) (p q : List Move) (t : ℕ) :
    timesFrom skip t (p ++ q) =
      timesFrom skip t p ++ timesFrom skip (t + p.length) q := by
  induction p generalizing t with
  | nil => simp [timesFrom]
  | cons m p ih =>
      by_cases hm : m = skip <;>
        simp [timesFrom, hm, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

@[simp] theorem offset_zero {k : ℕ} (x : Fin (k + 1) → Fin 3) :
    offset x 0 = 0 := by simp [offset]

@[simp] theorem offset_succ {k : ℕ} (x : Fin (k + 1) → Fin 3) (b : Fin k) :
    offset x b.succ = width (x 0) + offset (fun i => x i.succ) b := by
  classical
  simp [offset, Finset.sum_filter, Fin.sum_univ_succ]

@[simp] theorem trace_succ {k : ℕ} (x : Fin (k + 1) → Fin 3) :
    trace x = block (x 0) ++ trace (fun i => x i.succ) := by
  simp [trace, List.ofFn_succ]

/-- Global timestamp bridge: local tables plus offsets are exactly the literal
parser of the concatenated moves, not an assumed realizability property. -/
theorem times_trace (skip : Move) (loc : Fin 3 → Fin 3 → ℕ)
    (hblock : ∀ c, timesFrom skip 0 (block c) = List.ofFn (loc c))
    {k : ℕ} (x : Fin k → Fin 3) :
    timesFrom skip 0 (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => offset x b + loc (x b) j))).flatten := by
  induction k with
  | zero => simp [trace, timesFrom]
  | succ k ih =>
      rw [trace_succ, timesFrom_append, Nat.zero_add, hblock]
      have hshift := timesFrom_add skip (trace (fun i => x i.succ)) 0 (width (x 0))
      simp only [Nat.zero_add] at hshift
      rw [show (block (x 0)).length = width (x 0) from rfl, hshift, ih]
      simp [List.ofFn_succ, List.map_flatten, List.map_ofFn, Function.comp_def, Nat.add_assoc]

/-- The A timestamps read from the source path agree with the construction. -/
theorem trace_timesA {k : ℕ} (x : Fin k → Fin 3) :
    timesA (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampA x (b, j)))).flatten := by
  exact times_trace .V localA (fun c => (block_data c).2.2.2.2.1) x

/-- The B timestamps read from the source path agree with the construction. -/
theorem trace_timesB {k : ℕ} (x : Fin k → Fin 3) :
    timesB (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampB x (b, j)))).flatten := by
  exact times_trace .H localB (fun c => (block_data c).2.2.2.2.2) x

/-- Every constructed signature has a literal allowed source path as witness. -/
theorem block_realizes {k : ℕ} (x : Fin k → Fin 3) :
    Realizes (blockSignature x) (trace x) := by
  exact ⟨trace_allowed x, (trace_consumption x).1, (trace_consumption x).2,
    stampA x, stampB x, trace_timesA x, trace_timesB x, rfl⟩

/-- Exponentially many distinct signatures are actually generated by legal
source paths.  The conclusion contains the full witnesses, not an inclusion
hypothesis about an unspecified candidate family. -/
theorem reachable_three_power (k : ℕ) :
    ∃ F : Finset (Signature ((Fin k × Fin 3) × (Fin k × Fin 3))),
      F.card = 3 ^ k ∧ ∀ s ∈ F, ∃ p, Realizes s p := by
  classical
  refine ⟨blockFamily k, blockFamily_card k, ?_⟩
  intro s hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨trace x, block_realizes x⟩

end OneHotPruning
