module

public import MuFingerprint.Defs

@[expose] public section

namespace MuFingerprint

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

@[simp] theorem pathCount_old {n : ℕ} (N : Network α n)
    (mark : Option α) (children : Finset (Fin n)) (i : Fin n) (a : α) :
    pathCount (.snoc N mark children) i.castSucc a = pathCount N i a := by
  simp [pathCount, Path]

/-- Partition the actual paths by their first edge. -/
theorem pathCount_new {n : ℕ} (N : Network α n)
    (mark : Option α) (children : Finset (Fin n)) (a : α) :
    pathCount (.snoc N mark children) (Fin.last n) a =
      (if mark = some a then 1 else 0) + ∑ c ∈ children, pathCount N c a := by
  classical
  let Stop := if mark = some a then Unit else Empty
  let : Fintype Stop := by
    dsimp [Stop]
    split <;> infer_instance
  have hType : Path (Network.snoc N mark children) (Fin.last n) a =
      (Stop ⊕ (Σ c : {c // c ∈ children}, Path N c.1 a)) := by
    rw [Path, Fin.lastCases_last]
  have hStop : Fintype.card Stop = (if mark = some a then 1 else 0) := by
    by_cases h : mark = some a
    · rw [ite_eq_left h]
      have he : Stop = Unit := ite_eq_left h
      simpa using Fintype.card_congr (Equiv.cast he)
    · rw [ite_eq_right h]
      have he : Stop = Empty := ite_eq_right h
      simpa using Fintype.card_congr (Equiv.cast he)
  calc
    pathCount (.snoc N mark children) (Fin.last n) a =
        Fintype.card (Stop ⊕ (Σ c : {c // c ∈ children}, Path N c.1 a)) :=
      Fintype.card_congr (Equiv.cast hType)
    _ = _ := by
      rw [Fintype.card_sum, Fintype.card_sigma, hStop]
      congr 1
      change (∑ c : {c // c ∈ children}, pathCount N c.val a) =
        ∑ c ∈ children, pathCount N c a
      exact Finset.sum_coe_sort children (fun c => pathCount N c a)

omit [DecidableEq α] in
@[simp] theorem eval_old {R : Type*} [AddCommMonoid R] {n : ℕ}
    (N : Network α n) (mark : Option α) (children : Finset (Fin n))
    (w : α → R) (i : Fin n) :
    eval (.snoc N mark children) w i.castSucc = eval N w i := by
  simp [eval]

omit [DecidableEq α] in
@[simp] theorem eval_new {R : Type*} [AddCommMonoid R] {n : ℕ}
    (N : Network α n) (mark : Option α) (children : Finset (Fin n)) (w : α → R) :
    eval (.snoc N mark children) w (Fin.last n) =
      seed mark w + ∑ c ∈ children, eval N w c := by
  simp [eval]

/-- Scalar DP specialization for a single target. -/
theorem count_eq_eval {n : ℕ} (N : Network α n) (i : Fin n) (a : α) :
    pathCount N i a = eval N (fun b => if b = a then 1 else 0) i := by
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [pathCount_new, eval_new]
        congr 1
        · cases mark <;> simp [seed]
        · exact Finset.sum_congr rfl (fun c _ => ih c)
      · simpa using ih j

/-- The integer scalar evaluation is exactly a linear combination
of the actual path-count vector, with no assumption on the number of paths. -/
theorem eval_eq_linearHash [Fintype α] {n : ℕ}
    (N : Network α n) (w : α → ℤ) (i : Fin n) :
    eval N w i = linearHash (pathCount N i) w := by
  classical
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [eval_new]
        simp_rw [ih, linearHash, pathCount_new, Nat.cast_add, Nat.cast_sum,
          add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        cases mark <;> simp [seed]
      · simpa [linearHash] using ih j

omit [DecidableEq α] in
theorem evalNat_cast {n : ℕ} (N : Network α n) (w : α → ℕ) (i : Fin n) :
    ((eval N w i : ℕ) : ℤ) = eval N (fun a => (w a : ℤ)) i := by
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [eval_new, Nat.cast_add, Nat.cast_sum]
        congr 1
        · cases mark <;> rfl
        · exact Finset.sum_congr rfl (fun c _ => ih c)
      · simpa using ih j

theorem mass_eq_total_paths [Fintype α] {n : ℕ}
    (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i = ∑ a, pathCount N i a := by
  apply Int.ofNat_inj.mp
  rw [evalNat_cast, eval_eq_linearHash]
  simp [linearHash]

omit [DecidableEq α] in
theorem eval_mono {n : ℕ} (N : Network α n) {w z : α → ℕ}
    (hw : ∀ a, w a ≤ z a) (i : Fin n) : eval N w i ≤ eval N z i := by
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [eval_new]
        apply Nat.add_le_add
        · cases mark <;> simp [seed, hw]
        · exact Finset.sum_le_sum (fun c _ => ih c)
      · simpa using ih j

omit [DecidableEq α] in
theorem eval_const_mul {n : ℕ} (N : Network α n) (w : α → ℕ)
    (b : ℕ) (i : Fin n) :
    eval N (fun a => b * w a) i = b * eval N w i := by
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [eval_new]
        simp_rw [ih]
        rw [← Finset.mul_sum]
        cases mark <;> simp [seed, mul_add]
      · simpa using ih j

theorem geometric_fin_sum (n : ℕ) :
    1 + ∑ i : Fin n, 2 ^ i.val = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← Nat.add_assoc, ih, pow_succ]
      omega

omit [DecidableEq α] in
/-- All marked paths from vertex i together number at most 2^i. -/
theorem mass_bound {n : ℕ} (N : Network α n) (i : Fin n) :
    eval N (fun _ => (1 : ℕ)) i ≤ 2 ^ i.val := by
  induction N with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [eval_new, Fin.val_last]
        have hs : seed mark (fun _ => (1 : ℕ)) ≤ 1 := by cases mark <;> simp [seed]
        calc
          _ ≤ 1 + ∑ c ∈ children, 2 ^ c.val :=
            Nat.add_le_add hs (Finset.sum_le_sum (fun c _ => ih c))
          _ ≤ 1 + ∑ c : Fin n, 2 ^ c.val := by
            apply Nat.add_le_add_left
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Nat.zero_le _)
          _ = 2 ^ n := geometric_fin_sum n
      · simpa using ih j

omit [DecidableEq α] in
/-- The sharper instance-dependent magnitude bound. -/
theorem scalar_bound_by_mass {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) :
    eval N (fun a => (w a).val) i ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
  have hw : ∀ a, (w a).val ≤ Q - 1 := by intro a; exact Nat.le_sub_one_of_lt (w a).isLt
  calc
    _ ≤ eval N (fun _ => Q - 1) i := eval_mono N hw i
    _ = (Q - 1) * eval N (fun _ => (1 : ℕ)) i := by
      simpa using eval_const_mul N (fun _ => (1 : ℕ)) (Q - 1) i

omit [DecidableEq α] in
/-- A uniform bound in the vertex index. -/
theorem scalar_bound {n Q : ℕ} (N : Network α n) (w : Sample α Q)
    (i : Fin n) : eval N (fun a => (w a).val) i ≤ (Q - 1) * 2 ^ i.val := by
  calc
    _ ≤ (Q - 1) * eval N (fun _ => (1 : ℕ)) i := scalar_bound_by_mass N w i
    _ ≤ (Q - 1) * 2 ^ i.val := Nat.mul_le_mul_left _ (mass_bound N i)

omit [DecidableEq α] in
/-- One scalar sweep charges exactly one addition per graph edge. -/
theorem additionTrace_length {n : ℕ} (N : Network α n) :
    (additionTrace N).length = edgeCount N := by
  induction N with
  | empty => rfl
  | snoc N mark children ih => simp [additionTrace, edgeCount, ih]

end MuFingerprint
