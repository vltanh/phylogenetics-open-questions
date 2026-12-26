import Mathlib

/-! Sparse rational polynomials and sound coefficient bounds on real boxes.
The operations, including exponent collection, are executable over rationals.
This file is a source-reviewed draft; compilation has not been run. -/
namespace PolynomialBox
open scoped BigOperators

structure Term (d : ℕ) where
  coeff : ℚ
  expo : Fin d → ℕ

abbrev Poly (d : ℕ) := List (Term d)

noncomputable def monomial {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, x i ^ a i

noncomputable def termEval {d : ℕ} (t : Term d) (x : Fin d → ℝ) : ℝ :=
  (t.coeff : ℝ) * monomial t.expo x

noncomputable def eval {d : ℕ} : Poly d → (Fin d → ℝ) → ℝ
  | [], _ => 0
  | t :: p, x => termEval t x + eval p x

def radiusTerm {d : ℕ} (t : Term d) (r : Fin d → ℚ) : ℚ :=
  |t.coeff| * ∏ i, r i ^ t.expo i

def radiusNorm {d : ℕ} : Poly d → (Fin d → ℚ) → ℚ
  | [], _ => 0
  | t :: p, r => radiusTerm t r + radiusNorm p r

def add {d : ℕ} (p q : Poly d) : Poly d := p ++ q

def scale {d : ℕ} (c : ℚ) (p : Poly d) : Poly d :=
  p.map fun t => ⟨c * t.coeff, t.expo⟩

def mulTerm {d : ℕ} (t u : Term d) : Term d :=
  ⟨t.coeff * u.coeff, fun i => t.expo i + u.expo i⟩

def mul {d : ℕ} : Poly d → Poly d → Poly d
  | [], _ => []
  | t :: p, q => q.map (mulTerm t) ++ mul p q

def const {d : ℕ} (c : ℚ) : Poly d := [⟨c, fun _ => 0⟩]

def variable {d : ℕ} (i : Fin d) : Poly d :=
  [⟨1, fun j => if j = i then 1 else 0⟩]

/-- Pointwise finite comparison keeps normalization computational. -/
def insertTerm {d : ℕ} (t : Term d) : Poly d → Poly d
  | [] => [t]
  | u :: p =>
      if ∀ i, t.expo i = u.expo i then
        ⟨t.coeff + u.coeff, u.expo⟩ :: p
      else u :: insertTerm t p

def normalize {d : ℕ} : Poly d → Poly d
  | [] => []
  | t :: p => insertTerm t (normalize p)

lemma monomial_add {d : ℕ} (a b : Fin d → ℕ) (x : Fin d → ℝ) :
    monomial (fun i => a i + b i) x = monomial a x * monomial b x := by
  simp only [monomial, pow_add, Finset.prod_mul_distrib]

lemma termEval_mulTerm {d : ℕ} (t u : Term d) (x : Fin d → ℝ) :
    termEval (mulTerm t u) x = termEval t x * termEval u x := by
  simp only [mulTerm, termEval, Rat.cast_mul, monomial_add]
  ring

lemma eval_append {d : ℕ} (p q : Poly d) (x : Fin d → ℝ) :
    eval (p ++ q) x = eval p x + eval q x := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => simp only [List.cons_append, eval, ih]; ring

lemma eval_add {d : ℕ} (p q : Poly d) (x : Fin d → ℝ) :
    eval (add p q) x = eval p x + eval q x := eval_append p q x

lemma eval_scale {d : ℕ} (c : ℚ) (p : Poly d) (x : Fin d → ℝ) :
    eval (scale c p) x = (c : ℝ) * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons t p ih =>
      change termEval ⟨c * t.coeff, t.expo⟩ x + eval (scale c p) x = _
      rw [ih]
      simp only [termEval, eval, Rat.cast_mul]
      ring

lemma eval_mulTerm_map {d : ℕ} (t : Term d) (p : Poly d) (x : Fin d → ℝ) :
    eval (p.map (mulTerm t)) x = termEval t x * eval p x := by
  induction p with
  | nil => simp [eval]
  | cons u p ih =>
      simp only [List.map_cons, eval, termEval_mulTerm, ih]
      ring

lemma eval_mul {d : ℕ} (p q : Poly d) (x : Fin d → ℝ) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
      rw [mul, eval_append, eval_mulTerm_map, ih]
      simp only [eval]
      ring

lemma eval_const {d : ℕ} (c : ℚ) (x : Fin d → ℝ) :
    eval (const c) x = (c : ℝ) := by
  simp [const, eval, termEval, monomial]

lemma eval_variable {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    eval (variable i) x = x i := by
  classical
  simp only [variable, eval, termEval, Rat.cast_one, one_mul, add_zero, monomial]
  calc
    (∏ j, x j ^ (if j = i then 1 else 0)) =
        ∏ j, if j = i then x i else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    _ = x i := by simp

lemma eval_insertTerm {d : ℕ} (t : Term d) (p : Poly d) (x : Fin d → ℝ) :
    eval (insertTerm t p) x = termEval t x + eval p x := by
  induction p with
  | nil => simp [insertTerm, eval]
  | cons u p ih =>
      by_cases h : ∀ i, t.expo i = u.expo i
      · have he : t.expo = u.expo := funext h
        simp only [insertTerm, if_pos h, eval, termEval, Rat.cast_add, he]
        ring
      · simp only [insertTerm, if_neg h, eval, ih]
        ring

lemma eval_normalize {d : ℕ} (p : Poly d) (x : Fin d → ℝ) :
    eval (normalize p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons t p ih => rw [normalize, eval_insertTerm, ih, eval]

/-- This elementary cast lemma avoids any computational oracle for real casts. -/
lemma cast_finset_prod {d : ℕ} (s : Finset (Fin d)) (f : Fin d → ℚ) :
    ((∏ i ∈ s, f i : ℚ) : ℝ) = ∏ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi, Rat.cast_mul, ih]

lemma cast_radiusTerm {d : ℕ} (t : Term d) (r : Fin d → ℚ) :
    (radiusTerm t r : ℝ) = |(t.coeff : ℝ)| * ∏ i, (r i : ℝ) ^ t.expo i := by
  unfold radiusTerm
  rw [Rat.cast_mul, Rat.cast_abs, cast_finset_prod]
  simp only [Rat.cast_pow]

lemma monomial_abs_bound {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℝ)
    (r : Fin d → ℚ) (hx : ∀ i, |x i| ≤ (r i : ℝ)) :
    |monomial a x| ≤ ∏ i, (r i : ℝ) ^ a i := by
  rw [monomial, Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) (a i)

lemma termEval_abs_bound {d : ℕ} (t : Term d) (x : Fin d → ℝ)
    (r : Fin d → ℚ) (hx : ∀ i, |x i| ≤ (r i : ℝ)) :
    |termEval t x| ≤ (radiusTerm t r : ℝ) := by
  rw [termEval, abs_mul, cast_radiusTerm]
  exact mul_le_mul_of_nonneg_left (monomial_abs_bound t.expo x r hx)
    (abs_nonneg (t.coeff : ℝ))

/-- A rational coefficient certificate bounds a real polynomial on the entire box. -/
theorem eval_abs_le_radiusNorm {d : ℕ} (p : Poly d) (x : Fin d → ℝ)
    (r : Fin d → ℚ) (hx : ∀ i, |x i| ≤ (r i : ℝ)) :
    |eval p x| ≤ (radiusNorm p r : ℝ) := by
  induction p with
  | nil => simp [eval, radiusNorm]
  | cons t p ih =>
      rw [eval, radiusNorm, Rat.cast_add]
      exact (abs_add (termEval t x) (eval p x)).trans
        (add_le_add (termEval_abs_bound t x r hx) ih)

/-- Normalization is sound; finite rational inequalities certify all real inputs. -/
theorem normalized_certificate {d : ℕ} (p : Poly d) (r : Fin d → ℚ) (b : ℚ)
    (hcert : radiusNorm (normalize p) r ≤ b)
    (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ (r i : ℝ)) :
    |eval p x| ≤ (b : ℝ) := by
  rw [← eval_normalize p x]
  have h := eval_abs_le_radiusNorm (normalize p) x r hx
  have hb : (radiusNorm (normalize p) r : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hcert
  exact h.trans hb

end PolynomialBox
