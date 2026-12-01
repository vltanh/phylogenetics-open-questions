module

public import UpperFacets.Lifting

@[expose] public section
noncomputable section
namespace UpperFacets
open scoped BigOperators

theorem anchor_injective (n : ℕ) : Function.Injective (anchor n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (Option.some.inj h)

theorem ordinary_anchor_two (n : ℕ) : Ordinary n (anchor n 2) := by
  constructor <;> intro h <;> have H := anchor_injective n h <;> norm_num at H

theorem pull_symmetric {α : Type} [DecidableEq α] (p : α)
    (A : Coeff (Option α)) (hs : Symmetric A) : Symmetric (pull p A) := by
  intro i j
  by_cases hip : i = p <;> by_cases hjp : j = p
  · subst i; subst j; rfl
  · subst i
    simp [pull, hjp, hs (some p) (some j)]
  · subst j
    simp [pull, hip, hs (some i) (some p)]
  · simp [pull, hip, hjp, hs (some i) (some j)]

/-- All diagonal changes are invisible to the actual witness objectives. -/
theorem eval_congr {n : ℕ} (w : Witness n) (A B : Coeff (Labels n))
    (h : ∀ i j, i ≠ j → A i j = B i j) : eval w A = eval w B := by
  induction w with
  | base r =>
    simp only [eval, baseEval]
    apply Finset.sum_congr rfl
    intro e _
    have he : (edgePairs e).1 ≠ (edgePairs e).2 := by fin_cases e <;> decide
    rw [h _ _ he]
  | @grow n p hp w ih =>
    simp only [eval]
    rw [h none (some p) (by simp)]
    congr 1
    apply ih
    intro i j hij
    have ho : A (some i) (some j) = B (some i) (some j) :=
      h _ _ (by simpa)
    have hi : A none (some i) = B none (some i) := h _ _ (by simp)
    have hj : A none (some j) = B none (some j) := h _ _ (by simp)
    simp [pull, ho, hi, hj]

theorem eval_add {n : ℕ} (w : Witness n) (A B : Coeff (Labels n)) :
    eval w (fun i j => A i j + B i j) = eval w A + eval w B := by
  induction w with
  | base r => simp [eval, baseEval, mul_add, Finset.sum_add_distrib]
  | @grow n p hp w ih =>
    have hP : pull p (fun i j => A i j + B i j) =
        fun i j => pull p A i j + pull p B i j := by
      funext i j; dsimp [pull]; split_ifs <;> ring
    simp only [eval, hP, ih]
    ring

theorem eval_smul {n : ℕ} (w : Witness n) (t : ℝ) (A : Coeff (Labels n)) :
    eval w (fun i j => t * A i j) = t * eval w A := by
  induction w with
  | base r =>
    simp only [eval, baseEval]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  | @grow n p hp w ih =>
    have hP : pull p (fun i j => t * A i j) = fun i j => t * pull p A i j := by
      funext i j; dsimp [pull]; split_ifs <;> ring
    simp only [eval, hP, ih]
    ring

theorem eval_zero {n : ℕ} (w : Witness n) : eval w (fun _ _ => 0) = 0 := by
  induction w with
  | base r => simp [eval, baseEval]
  | @grow n p hp w ih =>
    have hP : pull p (fun _ _ => 0) = fun _ _ => 0 := by
      funext i j; simp [pull]
    simp [eval, hP, ih]

/-- Row sums of every concrete weighted point are exactly two. -/
theorem eval_rows {n : ℕ} (w : Witness n) (f : Labels n → ℝ) :
    eval w (fun i j => f i + f j) = 2 * ∑ i, f i := by
  induction w with
  | base r =>
    fin_cases r <;> norm_num [eval, baseEval, baseRows, edgePairs,
      Fin.sum_univ_succ] <;> ring
  | @grow n p hp w ih =>
    let f' : Labels n → ℝ := fun i =>
      if i = p then (f (some p) + f none) / 2 else f (some i)
    have hP : ∀ i j, i ≠ j →
        pull p (fun i j => f i + f j) i j = f' i + f' j := by
      intro i j hij
      by_cases hip : i = p <;> by_cases hjp : j = p
      · exact (hij (hip.trans hjp.symm)).elim
      · simp [pull, f', hip, hjp]; ring
      · simp [pull, f', hip, hjp]; ring
      · simp [pull, f', hip, hjp]
    have hsum : (∑ i, f' i) = (∑ i, f (some i)) + (f none - f (some p)) / 2 := by
      have hfun : f' = fun i => f (some i) +
          if i = p then (f none - f (some p)) / 2 else 0 := by
        funext i; by_cases hip : i = p <;> simp [f', hip] <;> ring
      rw [hfun, Finset.sum_add_distrib]
      simp
    simp only [eval]
    rw [eval_congr w _ _ hP, ih, hsum, Fintype.sum_option]
    ring

/-- The distinguished coordinate is one at every stage. -/
theorem eval_special {n : ℕ} (w : Witness n) :
    eval w (special (anchor n 0) (anchor n 1)) = 1 := by
  induction w with
  | base r =>
    fin_cases r <;> norm_num [eval, baseEval, baseRows, edgePairs, special,
      anchor, Fin.sum_univ_succ]
  | @grow n p hp w ih =>
    have hP : ∀ i j, i ≠ j →
        pull p (special (some (anchor n 0)) (some (anchor n 1))) i j =
          special (anchor n 0) (anchor n 1) i j := by
      intro i j hij
      by_cases hip : i = p <;> by_cases hjp : j = p
      · exact (hij (hip.trans hjp.symm)).elim
      · subst i; simp [pull, special, hjp, hp.1, hp.2]
      · subst j; simp [pull, special, hip, hp.1, hp.2]
      · simp [pull, special, hip, hjp]
    simp only [eval, anchor]
    rw [eval_congr w _ _ hP, ih]
    simp [special]

/-- Exact base rank: no affine normals other than row sums and coordinate 01. -/
theorem base_normal (A : Coeff (Fin 5)) (hs : Symmetric A)
    (c : ℝ) (h : ∀ r : Fin 9, baseEval r A = c) : NormalAt 0 1 A := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  norm_num [baseEval, baseRows, edgePairs, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  let f : Fin 5 → ℝ := ![
    A 0 2 - (A 2 3 + A 2 4 - A 3 4) / 2,
    A 1 2 - (A 2 3 + A 2 4 - A 3 4) / 2,
    (A 2 3 + A 2 4 - A 3 4) / 2,
    (A 2 3 + A 3 4 - A 2 4) / 2,
    (A 2 4 + A 3 4 - A 2 3) / 2]
  refine ⟨f, A 0 1 - f 0 - f 1, ?_⟩
  intro i j hij
  have s10 := hs 1 0
  have s20 := hs 2 0
  have s30 := hs 3 0
  have s40 := hs 4 0
  have s21 := hs 2 1
  have s31 := hs 3 1
  have s41 := hs 4 1
  have s32 := hs 3 2
  have s42 := hs 4 2
  have s43 := hs 4 3
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [f, special] <;> linarith

/-- The main inductive affine-rank certificate for the actual expanded points. -/
theorem constant_implies_normal (n : ℕ) (A : Coeff (Labels n))
    (hs : Symmetric A) (h : Constant n A) : NormalForm n A := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := h
    exact base_normal A hs c (fun r => hc (.base r))
  | succ n ih =>
    apply normal_lift (anchor n) (anchor_injective n) A hs
    intro p hp
    apply ih (pull p A) (pull_symmetric p A hs)
    obtain ⟨c, hc⟩ := h
    refine ⟨c - A none (some p), ?_⟩
    intro w
    have H := hc (.grow p hp w)
    change A none (some p) + eval w (pull p A) = c at H
    linarith

/-- Every listed normal is constant, with its exact common value. -/
theorem normal_value {n : ℕ} (A : Coeff (Labels n)) (f : Labels n → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → A i j = f i + f j +
      t * special (anchor n 0) (anchor n 1) i j) (w : Witness n) :
    eval w A = (2 * ∑ i, f i) + t := by
  rw [eval_congr w A _ h, eval_add, eval_rows, eval_smul, eval_special]
  ring

/-- Full affine-normal characterization; together with normal uniqueness this
is an exact affine-rank certificate, uniform in the number of leaves. -/
theorem affine_normal_certificate (n : ℕ) (A : Coeff (Labels n)) (hs : Symmetric A) :
    Constant n A ↔ NormalForm n A := by
  constructor
  · exact constant_implies_normal n A hs
  · rintro ⟨f, t, h⟩
    exact ⟨(2 * ∑ i, f i) + t, fun w => normal_value A f t h w⟩

/-- The n+6 normal parameters are independent; diagonal entries are excluded. -/
theorem normal_unique {α : Type} [DecidableEq α]
    (e : Fin 5 → α) (he : Function.Injective e) (f : α → ℝ) (t : ℝ)
    (h : ∀ i j, i ≠ j → f i + f j + t * special (e 0) (e 1) i j = 0) :
    (∀ i, f i = 0) ∧ t = 0 := by
  have ha (i j : Fin 5) (hij : i ≠ j) : e i ≠ e j := fun H => hij (he H)
  have h23 := h (e 2) (e 3) (ha 2 3 (by decide))
  have h24 := h (e 2) (e 4) (ha 2 4 (by decide))
  have h34 := h (e 3) (e 4) (ha 3 4 (by decide))
  simp [special, ha 2 0 (by decide), ha 2 1 (by decide),
    ha 3 0 (by decide), ha 3 1 (by decide)] at h23 h24 h34
  have hz2 : f (e 2) = 0 := by linarith
  have all_zero : ∀ i, f i = 0 := by
    intro i
    by_cases hi : i = e 2
    · simpa [hi] using hz2
    have H := h i (e 2) hi
    simp [special, ha 2 0 (by decide), ha 2 1 (by decide), hz2] at H
    exact H
  refine ⟨all_zero, ?_⟩
  have H := h (e 0) (e 1) (ha 0 1 (by decide))
  simpa [special, all_zero] using H

end UpperFacets
