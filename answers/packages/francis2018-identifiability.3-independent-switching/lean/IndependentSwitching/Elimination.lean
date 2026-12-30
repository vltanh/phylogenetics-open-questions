module

public import IndependentSwitching.Profile

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Matrix Polynomial

variable {S T : Type*} [Fintype S] [Fintype T] {n b : ℕ}

theorem evaluation_apply (x : ℝ) (P : Matrix (Fin n) (Fin n) (Polynomial ℝ)) (i j : Fin n) :
    evaluated P x i j = (P i j).eval x := rfl

theorem first_row (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (x : ℝ) (q : Fin n → ℝ) (i : Fin n) (hi : i.val < b)
    (h : ∀ t, i.val + e t < n) :
    (evaluated (eliminationMatrix a b n d e) x *ᵥ q) i =
      x^a * q i - uniformWeight T * ∑ t, q ⟨i.val + e t, h t⟩ := by
  have he (j : Fin n) (t : T) : j.val = i.val + e t ↔ j = (⟨i.val + e t, h t⟩ : Fin n) :=
    ⟨fun eq => Fin.ext eq, fun eq => congrArg Fin.val eq⟩
  simp only [mulVec, dotProduct, evaluation_apply, eliminationMatrix, hi, ↓reduceIte, eval_sub,
    apply_ite (eval x), eval_mul, eval_finsetSum, eval_pow, eval_X, eval_C, eval_one, eval_zero,
    sub_mul, Finset.sum_sub_distrib, ite_mul, he, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := T))]
  simp

theorem other_row (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (x : ℝ) (q : Fin n → ℝ) (i : Fin n) (hi : ¬ i.val < b) :
    (evaluated (eliminationMatrix a b n d e) x *ᵥ q) i =
      q i - pathValue d x * q ⟨i.val - b, by omega⟩ := by
  have he (j : Fin n) : j.val = i.val - b ↔ j = (⟨i.val - b, by omega⟩ : Fin n) :=
    ⟨fun eq => Fin.ext eq, fun eq => congrArg Fin.val eq⟩
  simp [mulVec, dotProduct, evaluation_apply, eliminationMatrix, hi, apply_ite (eval x),
    pathPoly_eval, sub_mul, Finset.sum_sub_distrib, ite_mul, he]

/-- `lem:eliminate` Matching cross equations force a zero of the elimination determinant. -/
theorem power_solution (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (hb : 0 < b) (hn : b ≤ n) (he : ∀ t, b + e t ≤ n) {x y : ℝ}
    (hi : x^a = pathValue e y) (hj : y^b = pathValue d x) :
    (eliminationMatrix a b n d e).det.eval x = 0 := by
  change (evalRingHom x) (eliminationMatrix a b n d e).det = 0
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨powerVector n y, ?_, ?_⟩
  · intro heq
    have hz := congrFun heq ⟨0, hb.trans_le hn⟩
    simp [powerVector] at hz
  ext i
  change (evaluated (eliminationMatrix a b n d e) x *ᵥ powerVector n y) i = 0
  by_cases h : i.val < b
  · rw [first_row a d e x _ i h (fun t => by have := he t; omega), hi]
    simp only [powerVector, pathValue, pow_add, ← Finset.mul_sum]
    ring
  · rw [other_row a d e x _ i h, ← hj]
    simp only [powerVector, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_gt h), sub_self]

theorem power_majorant {v : ℝ} (hv : 0 < v) {q : Fin n → ℝ} (hq : q ≠ 0) :
    ∃ (m : ℝ) (i : Fin n), 0 < m ∧ |q i| = m * v^i.val ∧ ∀ j, |q j| ≤ m * v^(j:Fin n).val := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  obtain ⟨j, _, hm⟩ := Finset.exists_max_image Finset.univ (fun k => |q k| / v^k.val)
    ⟨i, Finset.mem_univ _⟩
  refine ⟨|q j| / v^j.val, j, ?_, (div_mul_cancel₀ _ (pow_pos hv j.val).ne').symm, ?_⟩
  · exact (div_pos (abs_pos.mpr hi) (pow_pos hv i.val)).trans_le (hm i (Finset.mem_univ _))
  · exact fun k => (div_le_iff₀ (pow_pos hv k.val)).mp (hm k (Finset.mem_univ _))

theorem first_bound (a : ℕ) (e : T → ℕ) {u v m : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < m) (q : Fin n → ℝ) (hmax : ∀ j, |q j| ≤ m * v^(j:Fin n).val)
    (i : Fin n) (h : ∀ t, i.val + e t < n)
    (heq : u^a * q i = uniformWeight T * ∑ t, q ⟨i.val + e t, h t⟩)
    (he : pathValue e v < u^a) : |q i| < m * v^i.val := by
  have hw : 0 ≤ uniformWeight T := by unfold uniformWeight; positivity
  apply lt_of_mul_lt_mul_left _ (pow_pos hu a).le
  calc
    u^a * |q i| = |u^a * q i| := by rw [abs_mul, abs_of_pos (pow_pos hu a)]
    _ = uniformWeight T * |∑ t, q ⟨i.val + e t, h t⟩| := by
      rw [heq, abs_mul, abs_of_nonneg hw]
    _ ≤ uniformWeight T * ∑ t, m * v^(i.val + e t) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun t _ => hmax ⟨i.val + e t, h t⟩))) hw
    _ = pathValue e v * (m * v^i.val) := by
      simp only [pow_add, pathValue, ← Finset.mul_sum]
      ring
    _ < u^a * (m * v^i.val) := mul_lt_mul_of_pos_right he (mul_pos hm (pow_pos hv _))

theorem elimination_det_ne (a : ℕ) (d : S → ℕ) (e : T → ℕ) [Nonempty S]
    (hb : 0 < b) (hen : ∀ t, b + e t ≤ n) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hi : pathValue e v < u^a) (hj : pathValue d u ≤ v^b) :
    (eliminationMatrix a b n d e).det.eval u ≠ 0 := by
  change (evalRingHom u) (eliminationMatrix a b n d e).det ≠ 0
  rw [RingHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨q, hq, hker⟩
  obtain ⟨m, j, hm, heq, hmax⟩ := power_majorant hv hq
  have hk (i : Fin n) : (evaluated (eliminationMatrix a b n d e) u *ᵥ q) i = 0 :=
    congrFun hker i
  suffices hlt : ∀ i : Fin n, |q i| < m * v^i.val from (hlt j).ne heq
  intro i
  generalize hval : i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have h := hk i
    by_cases hl : i.val < b
    · have hn (t : T) : i.val + e t < n := by have := hen t; omega
      rw [first_row a d e u q i hl hn, sub_eq_zero] at h
      exact hval ▸ first_bound a e hu hv hm q hmax i hn h hi
    · rw [other_row a d e u q i hl, sub_eq_zero] at h
      let l : Fin n := ⟨i.val - b, by omega⟩
      have hd : l.val = i.val - b := rfl
      have hx : |q l| < m * v^l.val := ih _ (by omega) l rfl
      change q i = pathValue d u * q l at h
      rw [h, abs_mul, abs_of_pos (pathValue_positive d hu)]
      calc
        pathValue d u * |q l| ≤ v^b * |q l| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
        _ < v^b * (m * v^l.val) := mul_lt_mul_of_pos_left hx (pow_pos hv _)
        _ = m * v^k := by rw [mul_left_comm, ← pow_add, show b + l.val = k by omega]

variable [Nonempty S] [Nonempty T]

/-- `lem:eliminate` A match with a variable cross distance certifies a nonzero determinant polynomial. -/
theorem nonconstant_elimination (a : ℕ) (d : S → ℕ) (e : T → ℕ)
    (hb : 0 < b) (hen : ∀ t, b + e t ≤ n) {x y : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (hi : x^a = pathValue e y) (hj : y^b = pathValue d x)
    (hne : ¬ ∃ c, ∀ t, e t = c) :
    (eliminationMatrix a b n d e).det ≠ 0 := by
  obtain ⟨u, hu, _, hux⟩ := fidelity_root hx hx1 (by decide : 0 < 2)
  obtain ⟨v, hv, hv1, hvy⟩ := fidelity_root hy hy1 (by decide : 0 < 2)
  have hei := path_square_strict e hv hv1 hne
  have hej := path_square d u
  rw [hvy, ← hi, ← hux, ← pow_mul, Nat.mul_comm, pow_mul] at hei
  rw [hux, ← hj, ← hvy, ← pow_mul, Nat.mul_comm, pow_mul] at hej
  have hdet := elimination_det_ne a d e hb hen hu hv
    ((sq_lt_sq₀ (pathValue_positive e hv).le (pow_pos hu _).le).mp hei)
    ((sq_le_sq₀ (pathValue_positive d hu).le (pow_pos hv _).le).mp hej)
  intro h
  exact hdet (by rw [h, eval_zero])

end IndependentSwitching
