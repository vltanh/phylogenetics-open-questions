module

public import StructurePair.Model

@[expose] public section

open scoped BigOperators

namespace StructurePair

open StructurePair

variable {C Ω : Type*} [Fintype C] [DecidableEq C] [Fintype Ω]

theorem match_total (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hπ : (∑ a, π a) = 1) (hL : ∀ a, ∑ x, left a x = 1)
    (hR : ∀ a, ∑ x, right a x = 1) :
    (∑ x, ∑ y, matchEmission π left right x y) = 1 := by
  have marginal (x : Ω) : (∑ y, matchEmission π left right x y) = singleEmission π left x := by
    unfold matchEmission singleEmission
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hR, mul_one]
  simp_rw [marginal]
  unfold singleEmission
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hL, mul_one]
  exact hπ

theorem match_marginal (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hL : ∀ x, singleEmission π left x = π x) (hR : ∀ a, ∑ y, right a y = 1)
    (x : Ω) :
    (∑ y, matchEmission π left right x y) = π x := by
  have hsum : (∑ y, matchEmission π left right x y) = singleEmission π left x := by
    unfold matchEmission singleEmission
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hR, mul_one]
  exact hsum.trans (hL x)

theorem forward_reset (ρ : ℝ) (w v : C → ℝ) (d : C) :
    forwardDense ρ w v d = forwardReset ρ w v d := by
  unfold forwardDense forwardReset resetMatrix
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ← Finset.sum_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

theorem backward_reset (ρ : ℝ) (w u : C → ℝ) (c : C) :
    backwardDense ρ w u c = backwardReset ρ w u c := by
  unfold backwardDense backwardReset resetMatrix
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_assoc]
  rw [Finset.sum_ite_eq, ← Finset.mul_sum]
  simp only [Finset.mem_univ, ↓reduceIte]

theorem viterbi_reset [Nonempty C] (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (w v : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ c, 0 ≤ v c) (d : C) :
    (Finset.univ.sup' Finset.univ_nonempty fun c => v c * resetMatrix ρ w c d) =
      max ((1 - ρ + ρ * w d) * v d)
        (ρ * w d * Finset.univ.sup' Finset.univ_nonempty v) := by
  let a := ρ * w d
  have ha : 0 ≤ a := mul_nonneg hρ (hw d)
  have hpersistence : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ'
  let W := fun c => v c * resetMatrix ρ w c d
  let best := (Finset.univ : Finset C).sup' Finset.univ_nonempty v
  let candidate := (Finset.univ : Finset C).sup' Finset.univ_nonempty W
  change candidate = max ((1 - ρ + a) * v d) (a * best)
  have diagonal : W d = (1 - ρ + a) * v d := by
    simp [W, a, resetMatrix, mul_comm]
  have offDiagonal (c : C) (h : c ≠ d) : W c = a * v c := by
    simp [W, a, resetMatrix, h, mul_comm]
  refine le_antisymm (Finset.sup'_le _ _ ?_) (max_le ?_ ?_)
  · intro c _
    by_cases h : c = d
    · subst c
      rw [diagonal]
      exact le_max_left _ _
    · rw [offDiagonal c h]
      exact le_trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' v (Finset.mem_univ c)) ha) (le_max_right _ _)
  · rw [← diagonal]
    exact Finset.le_sup' W (Finset.mem_univ d)
  · obtain ⟨c, hc, hbest⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    change best = v c at hbest
    rw [hbest]
    apply le_trans _ (Finset.le_sup' W hc)
    by_cases h : c = d
    · subst c
      rw [diagonal]
      exact mul_le_mul_of_nonneg_right (by linarith) (hv d)
    · rw [offDiagonal c h]

theorem grid_equivalent (S : Stage C) (fuel i j : ℕ) (f : Move) (d : C) :
    grid forwardReset S fuel i j f d = grid forwardDense S fuel i j f d := by
  induction fuel generalizing i j f d with
  | zero => rfl
  | succ fuel ih =>
    simp only [grid]
    split
    · simp only [forward_reset, ih]
    · rfl

private structure Cursor (C : Type*) where
  row : ℕ
  column : ℕ
  previous : Option (Move × C)
  mass : ℝ

private noncomputable def advance (S : Stage C) (p : Cursor C) (state : Move × C) : Cursor C :=
  let (f, d) := state
  let i := p.row + (consumed f).1
  let j := p.column + (consumed f).2
  let incoming := p.previous.elim (S.start f * S.w d)
    (fun (e, c) => S.move e f * resetMatrix S.ρ S.w c d)
  ⟨i, j, some state, p.mass * incoming * S.emit f d i j⟩

private noncomputable def endpoints (p : Cursor C) (i j : ℕ) (q : Option (Move × C)) : ℝ :=
  if p.row = i ∧ p.column = j ∧ p.previous = q then p.mass else 0

private noncomputable def accepted (S : Stage C) (p : Cursor C) (m n : ℕ) : ℝ :=
  if (p.row, p.column) = (m, n) then p.mass * p.previous.elim 0 (fun x => S.stop x.1)
  else 0

private theorem fold_accepted (S : Stage C) (m n : ℕ) (path : List (Move × C))
    (p : Cursor C) :
    accepted S (path.foldl (advance S) p) m n =
      p.mass * pathProbability S (m, n) (p.row, p.column) p.previous path := by
  induction path generalizing p with
  | nil =>
    simp only [List.foldl_nil, accepted, pathProbability]
    split <;> simp_all
  | cons x path ih =>
    rcases x with ⟨f, d⟩
    rw [List.foldl_cons, ih]
    simp only [advance, pathProbability]
    ring

private theorem accepted_eq_sum (S : Stage C) (p : Cursor C) (m n : ℕ) :
    accepted S p m n =
      ∑ state : Move × C, S.stop state.1 * endpoints p m n (some state) := by
  classical
  by_cases h : p.row = m ∧ p.column = n
  · rcases h with ⟨hi, hj⟩
    cases hp : p.previous with
    | none => simp [accepted, endpoints, hi, hj, hp]
    | some state =>
      simp only [accepted, endpoints, hi, hj, hp,
        ↓reduceIte, Option.elim_some, true_and, Option.some.injEq, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [mul_comm]
  · simp [accepted, endpoints, Prod.mk.injEq, h, ← and_assoc]

private theorem extend_endpoint (S : Stage C) (p : Cursor C)
    (i j : ℕ) (f : Move) (d : C) :
    endpoints (advance S p (f, d)) i j (some (f, d)) =
      if (consumed f).1 ≤ i ∧ (consumed f).2 ≤ j then
        let a := i - (consumed f).1
        let b := j - (consumed f).2
        S.emit f d i j *
          (S.start f * S.w d * endpoints p a b none +
            ∑ state : Move × C, (S.move state.1 f * resetMatrix S.ρ S.w state.2 d) *
              endpoints p a b (some state))
      else 0 := by
  classical
  unfold advance endpoints
  by_cases hfit : (consumed f).1 ≤ i ∧ (consumed f).2 ≤ j
  · have hi : p.row + (consumed f).1 = i ↔ p.row = i - (consumed f).1 := by omega
    have hj : p.column + (consumed f).2 = j ↔ p.column = j - (consumed f).2 := by omega
    simp only [hfit, ↓reduceIte, hi, hj, and_true]
    by_cases hcoord : p.row = i - (consumed f).1 ∧ p.column = j - (consumed f).2
    · cases p.previous with
      | none =>
        simp [hcoord.1, hcoord.2, Nat.sub_add_cancel hfit.1, Nat.sub_add_cancel hfit.2]
        ring
      | some x =>
        rcases x with ⟨e, c⟩
        simp only [hcoord.1, hcoord.2, Nat.sub_add_cancel hfit.1, Nat.sub_add_cancel hfit.2,
          true_and, ↓reduceIte,
          Option.elim_some, Option.some_ne_none, Option.some.injEq, mul_zero, zero_add, mul_ite]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
    · simp [← and_assoc, hcoord]
  · simp only [hfit, ↓reduceIte, and_true]
    have hcoord : ¬ (p.row + (consumed f).1 = i ∧ p.column + (consumed f).2 = j) := by
      omega
    simp [hcoord]

private def origin : Cursor C := ⟨0, 0, none, 1⟩

private noncomputable def cursor (S : Stage C) {k : ℕ} (p : Fin k → Move × C) : Cursor C :=
  (List.ofFn p).foldl (advance S) origin

private noncomputable def prefixSum (S : Stage C) (fuel i j : ℕ)
    (q : Option (Move × C)) : ℝ :=
  ∑ k ∈ Finset.range (fuel + 1), ∑ p : Fin k → Move × C, endpoints (cursor S p) i j q

private theorem ofFn_snoc {α : Type*} {k : ℕ} (p : Fin k → α) (a : α) :
    List.ofFn (Fin.snoc p a) = List.ofFn p ++ [a] := by
  rw [Fin.snoc_eq_append, List.ofFn_fin_append]
  simp

private theorem cursor_snoc (S : Stage C) {k : ℕ} (p : Fin k → Move × C)
    (a : Move × C) :
    cursor S (Fin.snoc p a) = advance S (cursor S p) a := by
  unfold cursor
  rw [ofFn_snoc, List.foldl_append]
  rfl

private theorem prefix_none (S : Stage C) (fuel i j : ℕ) :
    prefixSum S fuel i j none = if i = 0 ∧ j = 0 then 1 else 0 := by
  classical
  unfold prefixSum
  rw [Finset.sum_range_succ']
  have hzero (k : ℕ) : (∑ p : Fin (k + 1) → Move × C, endpoints (cursor S p) i j none) = 0 := by
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Move × C)
    rw [← e.sum_comp]
    simp [e, Fin.snocEquiv_apply, cursor_snoc, endpoints, advance]
  simp only [hzero, Finset.sum_const_zero, zero_add]
  simp [endpoints, cursor, origin, eq_comm (a := 0)]

private theorem sum_last (S : Stage C) (k i j : ℕ) (f : Move) (d : C) :
    (∑ p : Fin (k + 1) → Move × C, endpoints (cursor S p) i j (some (f, d))) =
      ∑ p : Fin k → Move × C, endpoints (advance S (cursor S p) (f, d)) i j (some (f, d)) := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Move × C)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Fin.snocEquiv_apply, cursor_snoc]
  have hchoose (x : Move × C) (p : Fin k → Move × C) :
      endpoints (advance S (cursor S p) x) i j (some (f, d)) =
        if x = (f, d) then endpoints (advance S (cursor S p) (f, d)) i j (some (f, d))
        else 0 := by
    split
    · rename_i h
      rw [h]
    · rename_i h
      rcases x with ⟨e, c⟩
      simp [endpoints, advance, h]
  calc
    _ = ∑ x : Move × C, if x = (f, d) then
        ∑ p : Fin k → Move × C, endpoints (advance S (cursor S p) (f, d)) i j (some (f, d))
        else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = (f, d)
      · subst x
        simp
      · simp only [hchoose x, h, ↓reduceIte, Finset.sum_const_zero]
    _ = _ := by simp [Finset.sum_ite_eq']

private theorem prefix_grid (S : Stage C) (fuel i j : ℕ) (f : Move) (d : C) :
    prefixSum S fuel i j (some (f, d)) = grid forwardDense S fuel i j f d := by
  classical
  induction fuel generalizing i j f d with
  | zero => simp [prefixSum, endpoints, cursor, origin, grid]
  | succ fuel ih =>
    conv_lhs => rw [prefixSum, Finset.sum_range_succ']
    simp only [sum_last]
    have empty : (∑ p : Fin 0 → Move × C, endpoints (cursor S p) i j (some (f, d))) = 0 := by
      simp [cursor, origin, endpoints]
    rw [empty, add_zero]
    simp only [grid]
    split
    · rename_i hfit
      let a := i - (consumed f).1
      let b := j - (consumed f).2
      let coefficient := fun state : Move × C => S.move state.1 f * resetMatrix S.ρ S.w state.2 d
      simp only [extend_endpoint, hfit, and_self, ↓reduceIte]
      have combine :
          (∑ k ∈ Finset.range (fuel + 1), ∑ p : Fin k → Move × C,
            S.emit f d i j * (S.start f * S.w d * endpoints (cursor S p) a b none +
              ∑ state : Move × C, coefficient state * endpoints (cursor S p) a b (some state))) =
            S.emit f d i j * (S.start f * S.w d * prefixSum S fuel a b none +
              ∑ state : Move × C, coefficient state * prefixSum S fuel a b (some state)) := by
        simp only [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, prefixSum]
        congr 1
        simp only [Finset.mul_sum]
        calc
          _ = ∑ k ∈ Finset.range (fuel + 1), ∑ state : Move × C, ∑ p : Fin k → Move × C,
              coefficient state * endpoints (cursor S p) a b (some state) := by
            apply Finset.sum_congr rfl
            intro k _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      change _ = S.emit f d i j * ((if a = 0 ∧ b = 0 then S.start f * S.w d else 0) +
        forwardDense S.ρ S.w (fun c => ∑ e, grid forwardDense S fuel a b e c * S.move e f) d)
      rw [combine, prefix_none]
      have step :
          (∑ state : Move × C, coefficient state * prefixSum S fuel a b (some state)) =
            forwardDense S.ρ S.w (fun c => ∑ e, grid forwardDense S fuel a b e c * S.move e f) d := by
        simp only [Fintype.sum_prod_type, coefficient, ih, forwardDense]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        ring
      rw [step]
      split <;> simp_all
    · rename_i hfit
      simp [extend_endpoint, hfit]

theorem path_sum_exact (S : Stage C) (m n : ℕ) :
    alignmentMass S m n = explicitMass S m n := by
  classical
  unfold alignmentMass explicitMass
  simp_rw [grid_equivalent, ← prefix_grid]
  rw [← Fintype.sum_prod_type (fun state : Move × C =>
    S.stop state.1 * prefixSum S (m + n) m n (some state))]
  simp only [prefixSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← accepted_eq_sum]
  simpa [cursor, origin] using fold_accepted S m n (List.ofFn p) (origin : Cursor C)

end StructurePair
