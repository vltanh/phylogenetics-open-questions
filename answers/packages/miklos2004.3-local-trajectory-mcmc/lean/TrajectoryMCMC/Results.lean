module
public import TrajectoryMCMC.Defs

@[expose] public section

open scoped BigOperators
open MeasureTheory Finset

namespace TrajectoryMCMC

theorem longRate_detailedBalance
    {μ r γ : ℝ} (_hμ : 0 < μ) (_hr : r ∈ Set.Ioo 0 1) (_hγ : γ ∈ Set.Ioo 0 1)
    (flanks : Bool) {n m : ℕ} {e : Event} (hvalid : nextLength n e = some m) :
    lengthPrior γ n * longRate μ r γ flanks n e =
      lengthPrior γ m * longRate μ r γ flanks m (inverse e) := by
  cases e with
  | insert j k =>
    by_cases h : 0 < k ∧ j ≤ n
    · have same : n + k = m := by simpa [nextLength, h] using hvalid
      subst m
      have back : nextLength (n+k) (.delete j k) = some n := by
        simp [nextLength, h.1, Nat.add_le_add_right h.2 k]
      simp only [lengthPrior, longRate, hvalid, inverse, back, pow_add]
      ring
    · simp [nextLength, h] at hvalid
  | delete j k =>
    by_cases h : 0 < k ∧ j + k ≤ n
    · have same : n - k = m := by simpa [nextLength, h] using hvalid
      subst m
      have end_eq : n - k + k = n := by omega
      have site : j ≤ n - k := by omega
      have back : nextLength (n-k) (.insert j k) = some n := by
        simp [nextLength, h.1, site, end_eq]
      have split_pow : γ ^ n = γ ^ (n-k) * γ ^ k := by
        rw [← pow_add, end_eq]
      simp only [lengthPrior, longRate, hvalid, inverse, back, split_pow]
      ring
    · simp [nextLength, h] at hvalid

theorem normalized_length_prior {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    HasSum (lengthPrior γ) 1 := by
  have h := (hasSum_geometric_of_lt_one hγ.1.le hγ.2).mul_left (1 - γ)
  have inverse : (1 - γ) * (1 - γ)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hγ.2.ne')
  change HasSum (fun n : ℕ => (1 - γ) * γ ^ n) 1
  simpa only [inverse] using h

theorem embedded_jump_normalizes (M : RateLaw) (n : ℕ) :
    HasSum (fun e => M.eventRate n e / M.exitRate n) 1 := by
  simpa only [div_self (M.exitPos n).ne'] using (M.total n).div_const (M.exitRate n)

private theorem jumpProduct_nonneg (M : RateLaw) (start : ℕ) (path : Path) :
    0 ≤ jumpProduct M start path := by
  induction path generalizing start with
  | nil => simp [jumpProduct]
  | cons e tail ih =>
    unfold jumpProduct
    split
    · exact le_rfl
    · rename_i m h
      exact mul_nonneg (div_nonneg (M.validRate h).le (M.exitPos start).le) (ih m)

private theorem jumpProduct_positive (M : RateLaw) (start endPoint : ℕ) (path : Path)
    (h : endLength start path = some endPoint) : 0 < jumpProduct M start path := by
  induction path generalizing start with
  | nil => simp [jumpProduct]
  | cons e tail ih =>
    cases valid : nextLength start e with
    | none => simp [endLength, valid] at h
    | some m =>
      have rest : endLength m tail = some endPoint := by simpa [endLength, valid] using h
      simp only [jumpProduct, valid]
      exact mul_pos (div_pos (M.validRate valid) (M.exitPos start)) (ih m rest)

theorem bridge_positive
    (M : RateLaw) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (a z : ℕ)
    (path : Path) (h : endLength a path = some z) :
    0 < bridgeMass M ρ a z path := by
  have main : 0 < (1 - ρ) * ρ ^ path.length * jumpProduct M a path :=
    mul_pos (mul_pos (sub_pos.mpr hρ.2) (pow_pos hρ.1 _)) (jumpProduct_positive M a z path h)
  unfold bridgeMass
  simp only [h, ite_true]
  apply add_pos_of_pos_of_nonneg main
  split
  all_goals
    first
    | exact le_rfl
    | split
      · exact le_rfl
      · exact div_nonneg (mul_nonneg
          (mul_nonneg (sub_nonneg.mpr hρ.2.le) (pow_nonneg hρ.1.le _))
          (jumpProduct_nonneg _ _ _)) (by positivity)

theorem adjustment_sites (a z : ℕ) (unequal : a ≠ z) :
    Nonempty (Fin (min a z + 1) ≃ {e : Event // nextLength a e = some z}) := by
  rcases lt_or_gt_of_ne unequal with forward | backward
  · have small : min a z = a := min_eq_left forward.le
    have length_pos : 0 < z - a := by omega
    refine ⟨{
      toFun := fun j => ⟨.insert j (z - a), ?_⟩
      invFun := fun e => ⟨(match e.val with
        | .insert j _ => j
        | .delete j _ => j), ?_⟩
      left_inv := ?_
      right_inv := ?_
    }⟩
    · have position : (j : ℕ) ≤ a := by have := j.isLt; omega
      have fits : a + (z - a) = z := by omega
      simp [nextLength, length_pos, position, fits]
    · rcases e with ⟨e, compatible⟩
      cases e with
      | insert j k =>
        by_cases valid : 0 < k ∧ j ≤ a
        · simp only [small]; omega
        · simp [nextLength, valid] at compatible
      | delete j k =>
        by_cases valid : 0 < k ∧ j + k ≤ a
        · have endpoint : a - k = z := by simpa [nextLength, valid] using compatible
          omega
        · simp [nextLength, valid] at compatible
    · intro j
      rfl
    · rintro ⟨event, compatible⟩
      cases event with
      | insert j k =>
        by_cases valid : 0 < k ∧ j ≤ a
        · have endpoint : a + k = z := by simpa [nextLength, valid] using compatible
          have same : z - a = k := by omega
          exact Subtype.ext (congrArg (Event.insert j) same)
        · simp [nextLength, valid] at compatible
      | delete j k =>
        by_cases valid : 0 < k ∧ j + k ≤ a
        · have endpoint : a - k = z := by simpa [nextLength, valid] using compatible
          omega
        · simp [nextLength, valid] at compatible
  · have small : min a z = z := min_eq_right backward.le
    have length_pos : 0 < a - z := by omega
    refine ⟨{
      toFun := fun j => ⟨.delete j (a - z), ?_⟩
      invFun := fun e => ⟨(match e.val with
        | .insert j _ => j
        | .delete j _ => j), ?_⟩
      left_inv := ?_
      right_inv := ?_
    }⟩
    · have position : (j : ℕ) + (a - z) ≤ a := by have := j.isLt; omega
      have fits : a - (a - z) = z := by omega
      simp [nextLength, length_pos, position, fits]
    · rcases e with ⟨e, compatible⟩
      cases e with
      | insert j k =>
        by_cases valid : 0 < k ∧ j ≤ a
        · have endpoint : a + k = z := by simpa [nextLength, valid] using compatible
          omega
        · simp [nextLength, valid] at compatible
      | delete j k =>
        by_cases valid : 0 < k ∧ j + k ≤ a
        · have endpoint : a - k = z := by simpa [nextLength, valid] using compatible
          simp only [small]; omega
        · simp [nextLength, valid] at compatible
    · intro j
      rfl
    · rintro ⟨event, compatible⟩
      cases event with
      | delete j k =>
        by_cases valid : 0 < k ∧ j + k ≤ a
        · have endpoint : a - k = z := by simpa [nextLength, valid] using compatible
          have same : a - z = k := by omega
          exact Subtype.ext (congrArg (Event.delete j) same)
        · simp [nextLength, valid] at compatible
      | insert j k =>
        by_cases valid : 0 < k ∧ j ≤ a
        · have endpoint : a + k = z := by simpa [nextLength, valid] using compatible
          omega
        · simp [nextLength, valid] at compatible

private theorem ownerStep_length {row : List (Option ℕ)} {e : Event} :
    (ownerStep row e).map List.length = nextLength row.length e := by
  cases e with
  | insert j k =>
    simp only [ownerStep, nextLength]
    split
    · rename_i h
      simp [List.length_append, List.length_replicate, List.length_take, List.length_drop,
        Nat.min_eq_left h.2]
      omega
    · rfl
  | delete j k =>
    simp only [ownerStep, nextLength]
    split
    · rename_i h
      have pos : j ≤ row.length := by omega
      simp [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left pos]
      omega
    · rfl

theorem owner_length (start : ℕ) (path : Path) :
    (owners start path).map List.length = endLength start path := by
  have general (row : List (Option ℕ)) (p : Path) :
      (ownerPath row p).map List.length = endLength row.length p := by
    induction p generalizing row with
    | nil => rfl
    | cons e p ih =>
      cases move : ownerStep row e with
      | none =>
        have h := ownerStep_length (row := row) (e := e)
        simp [move] at h
        simp [ownerPath, endLength, move, ← h]
      | some next =>
        have h := ownerStep_length (row := row) (e := e)
        simp [move] at h
        simp [ownerPath, endLength, move, ← h, ih]
  simpa [owners] using general ((List.range start).map some) path

theorem independent_site_conditional {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (factor : I → A → ℝ) (outside : ℝ)
    (outside_positive : 0 < outside) (_normalizers : ∀ i, 0 < ∑ a, factor i a) (x : I → A) :
    (outside * ∏ i, factor i (x i)) /
      (∑ y : I → A, outside * ∏ i, factor i (y i)) =
        ∏ i, factor i (x i) / (∑ a, factor i a) := by
  rw [← Finset.mul_sum, ← Fintype.prod_sum,
    mul_div_mul_left _ _ outside_positive.ne', Finset.prod_div_distrib]

private theorem collapsed_flow (x y qxy qyx : ℝ) (xp : 0 < x) (yp : 0 < y) :
    x * min qxy (y * qyx / x) = y * min qyx (x * qxy / y) := by
  rw [mul_min_of_nonneg _ _ xp.le, mul_min_of_nonneg _ _ yp.le]
  have a : x * (y * qyx / x) = y * qyx := by field_simp
  have b : y * (x * qxy / y) = x * qxy := by field_simp
  rw [a, b, min_comm]

theorem star_balance_of_positive_marginals
    {n q : ℕ} (M : TreeModel n q) (ρ : ℝ) (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (v : Vertices n) (s t : State n q)
    (hS : 0 < collapsed M observed v (canonical s v))
    (hT : 0 < collapsed M observed v (canonical t v)) :
    posteriorWeight M observed s * starKernel M ρ observed lengthMass v s t =
      posteriorWeight M observed t * starKernel M ρ observed lengthMass v t s := by
  classical
  unfold starKernel
  let X := canonical s v
  let Y := canonical t v
  by_cases same : X = Y
  · change posteriorWeight M observed s *
        ((acceptedMass M ρ observed lengthMass v X Y +
          (if X = Y then 1 - ∑' z : {z : State n q // canonical z v = z},
            acceptedMass M ρ observed lengthMass v X z.val else 0)) *
            posteriorWeight M observed t / collapsed M observed v Y) =
        posteriorWeight M observed t *
        ((acceptedMass M ρ observed lengthMass v Y X +
          (if Y = X then 1 - ∑' z : {z : State n q // canonical z v = z},
            acceptedMass M ρ observed lengthMass v Y z.val else 0)) *
            posteriorWeight M observed s / collapsed M observed v X)
    rw [same]
    ring
  · have diff : canonical s v ≠ canonical t v := same
    simp only [diff, Ne.symm diff, ite_false, add_zero]
    have flow :
        collapsed M observed v X * acceptedMass M ρ observed lengthMass v X Y =
          collapsed M observed v Y * acceptedMass M ρ observed lengthMass v Y X := by
      unfold acceptedMass
      exact collapsed_flow _ _ _ _ hS hT
    change posteriorWeight M observed s *
      (acceptedMass M ρ observed lengthMass v X Y * posteriorWeight M observed t /
        collapsed M observed v Y) = posteriorWeight M observed t *
      (acceptedMass M ρ observed lengthMass v Y X * posteriorWeight M observed s /
        collapsed M observed v X)
    have qa : acceptedMass M ρ observed lengthMass v X Y / collapsed M observed v Y =
        acceptedMass M ρ observed lengthMass v Y X / collapsed M observed v X :=
      (div_eq_div_iff hT.ne' hS.ne').mpr (by simpa [mul_comm] using flow)
    calc
      _ = (posteriorWeight M observed s * posteriorWeight M observed t) *
          (acceptedMass M ρ observed lengthMass v X Y / collapsed M observed v Y) := by ring
      _ = _ := by rw [qa]; ring

theorem acceptance_certificate (oldLo oldHi newLo newHi old new uLo uHi u : ℝ)
    (old_nonneg : 0 ≤ oldLo) (uniform_nonneg : 0 ≤ uLo)
    (old_interval : oldLo ≤ old ∧ old ≤ oldHi)
    (new_interval : newLo ≤ new ∧ new ≤ newHi)
    (uniform_interval : uLo ≤ u ∧ u ≤ uHi) :
    (uHi * oldHi ≤ newLo → u * old ≤ new) ∧
      (newHi < uLo * oldLo → new < u * old) := by
  constructor
  · intro accepted
    have upper_nonneg := (uniform_nonneg.trans uniform_interval.1).trans uniform_interval.2
    calc
      _ ≤ uHi * old := mul_le_mul_of_nonneg_right uniform_interval.2
        (old_nonneg.trans old_interval.1)
      _ ≤ uHi * oldHi := mul_le_mul_of_nonneg_left old_interval.2 upper_nonneg
      _ ≤ _ := accepted.trans new_interval.1
  · intro rejected
    calc
      _ ≤ newHi := new_interval.2
      _ < uLo * oldLo := rejected
      _ ≤ uLo * old := mul_le_mul_of_nonneg_left old_interval.1 uniform_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right uniform_interval.1 (old_nonneg.trans old_interval.1)

theorem exponential_tail_bound (x : ℝ) (M : ℕ) (hx : 0 ≤ x)
    (small : x < (M : ℝ) + 2) :
    (∑' k : ℕ, x ^ (M + 1 + k) / ((M + 1 + k).factorial : ℝ)) ≤
      x ^ (M + 1) / ((M + 1).factorial : ℝ) / (1 - x / ((M : ℝ) + 2)) := by
  let term (k : ℕ) : ℝ := x ^ (M + 1 + k) / ((M + 1 + k).factorial : ℝ)
  let ratio := x / ((M : ℝ) + 2)
  have denominator : 0 < (M : ℝ) + 2 := by positivity
  have ratio_nonneg : 0 ≤ ratio := div_nonneg hx denominator.le
  have ratio_lt : ratio < 1 := (div_lt_one denominator).mpr small
  have nonneg (k : ℕ) : 0 ≤ term k := by
    exact div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  have step (k : ℕ) : term (k + 1) ≤ term k * ratio := by
    have identity : term (k + 1) = term k * (x / ((M + 1 + k + 1 : ℕ) : ℝ)) := by
      have h : M + 1 + (k + 1) = (M + 1 + k) + 1 := by omega
      simp only [term, h, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [identity]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx denominator (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])) (nonneg k)
  have dominated (k : ℕ) : term k ≤ term 0 * ratio ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (step k).trans (mul_le_mul_of_nonneg_right ih ratio_nonneg)
  have geometric := (hasSum_geometric_of_lt_one ratio_nonneg ratio_lt).mul_left (term 0)
  have term_sum := Summable.of_nonneg_of_le nonneg dominated geometric.summable
  change (∑' k : ℕ, term k) ≤ _
  refine (term_sum.tsum_le_tsum dominated geometric.summable).trans_eq ?_
  rw [geometric.tsum_eq]
  simp [term, ratio, div_eq_mul_inv]

end TrajectoryMCMC
