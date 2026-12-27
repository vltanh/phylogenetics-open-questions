module

public import LocusHeights.Defs

@[expose] public section

namespace LocusHeights

open scoped BigOperators

theorem eval_append (p q : Poly) (a b : ℝ) : Poly.eval (p ++ q) a b = p.eval a b + q.eval a b := by
  simp [Poly.eval,List.sum_append]

private theorem eval_cons (t : Term) (p : Poly) (a b : ℝ) :
    Poly.eval (t :: p) a b = (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1 + p.eval a b := by
  rfl

theorem eval_mul (p q : Poly) (a b : ℝ) : (p.mul q).eval a b = p.eval a b * q.eval a b := by
  induction p with
  | nil => simp [Poly.mul,Poly.eval]
  | cons h t ih =>
    rw [Poly.mul,List.flatMap_cons,eval_append,eval_cons,add_mul]
    change Poly.eval (q.map fun j => (h.1 + j.1,h.2.1 + j.2.1,h.2.2 * j.2.2)) a b +
      Poly.eval (Poly.mul t q) a b = _
    rw [ih]
    congr 1
    unfold Poly.eval
    rw [List.map_map,← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro v _
    simp [Function.comp_apply,pow_add]
    ring

private theorem eval_insert (p : Poly) (t : Term) (a b : ℝ) :
    (p.insert t).eval a b = Poly.eval (t :: p) a b := by
  cases p with
  | nil => rfl
  | cons h p =>
    by_cases hk : key t = key h
    · have h₁ : t.1 = h.1 := congrArg (fun v : ℕ × ℕ => v.1) hk
      have h₂ : t.2.1 = h.2.1 := congrArg (fun v : ℕ × ℕ => v.2) hk
      by_cases hz : t.2.2 + h.2.2 = 0
      · simp only [Poly.insert,ite_eq_left hk,ite_eq_left hz,eval_cons,h₁,h₂]
        have hz' : (t.2.2 : ℝ) + (h.2.2 : ℝ) = 0 := by exact_mod_cast hz
        linear_combination (-a ^ h.1 * b ^ h.2.1) * hz'
      · simp [Poly.insert,hk,hz,eval_cons,h₁,h₂]
        ring
    · simp [Poly.insert,hk]

private theorem eval_fold (p : Poly) (a b : ℝ) :
    (p.foldr Poly.insert []).eval a b = p.eval a b := by
  induction p with
  | nil => rfl
  | cons h t ih => rw [List.foldr_cons,eval_insert,eval_cons,ih,eval_cons]

private theorem eval_filter_zero (p : Poly) (a b : ℝ) :
    Poly.eval (p.filter fun t => t.2.2 != 0) a b = p.eval a b := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    by_cases hz : h.2.2 = 0 <;> simp [hz,eval_cons,ih]

private theorem eval_merge (fuel : ℕ) (p q : Poly) (a b : ℝ) :
    Poly.eval (mergeTerms fuel p q) a b = p.eval a b + q.eval a b := by
  induction fuel generalizing p q with
  | zero => exact eval_append p q a b
  | succ fuel ih =>
    cases p with
    | nil => simp [mergeTerms,Poly.eval]
    | cons x xs =>
      cases q with
      | nil => simp [mergeTerms,Poly.eval]
      | cons y ys =>
        simp only [mergeTerms]
        split <;> simp only [eval_cons,ih] <;> abel

private theorem eval_sort (fuel : ℕ) (p : Poly) (a b : ℝ) :
    Poly.eval (sortTerms fuel p) a b = p.eval a b := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    simp only [sortTerms]
    split
    · rfl
    · rw [eval_merge,ih,ih,← eval_append,List.take_append_drop]

theorem eval_normalize (p : Poly) (a b : ℝ) : p.normalize.eval a b = p.eval a b := by
  rw [Poly.normalize,eval_fold,eval_sort,eval_filter_zero]


theorem eval_row {n : ℕ} (A : Fin n → Poly) (v : Fin n → Poly) (a b : ℝ) :
    Poly.eval ((List.finRange n).flatMap fun j => (A j).mul (v j)) a b =
      ∑ j, (A j).eval a b * (v j).eval a b := by
  rw [← List.sum_ofFn]
  have h (s : List (Fin n)) :
      Poly.eval (s.flatMap fun j => (A j).mul (v j)) a b =
        (s.map fun j => (A j).eval a b * (v j).eval a b).sum := by
    induction s with
    | nil => simp [Poly.eval]
    | cons j s ih => simp [List.flatMap_cons,eval_append,eval_mul,ih]
  simpa [List.ofFn_eq_map] using h (List.finRange n)

end LocusHeights
