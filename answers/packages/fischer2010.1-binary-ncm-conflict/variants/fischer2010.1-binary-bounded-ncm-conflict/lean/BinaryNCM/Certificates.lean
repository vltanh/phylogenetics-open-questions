module

public import BinaryNCM.Defs

/-! Exact rational Bernstein certificates for all 128 parameter corners.
The generator derives these from the seven-edge hidden-state sum. These identities
and nonnegativity claims are checked by exact rational coefficient arithmetic
with a proved real evaluation map. The Python checker recomputes the same
mathematics from its independent graph evaluator. -/

@[expose] public section
namespace BinaryNCM

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Exact coefficient-list arithmetic for the Bernstein checks. -/

namespace CertificateArithmetic

private def add : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: add xs ys

private def scale (a : ℚ) (xs : List ℚ) : List ℚ := xs.map (a * ·)

private def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: xs, ys => add (scale a ys) (0 :: mul xs ys)

private def pow (xs : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mul (pow xs n) xs

private def sum : List (List ℚ) → List ℚ
  | [] => []
  | xs :: xss => add xs (sum xss)

private def finSum {n : ℕ} (f : Fin n → List ℚ) : List ℚ := sum ((List.finRange n).map f)

/-- Horner evaluation of a coefficient list over the reals. -/
private noncomputable def eval (u : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: xs => (a : ℝ) + u * eval u xs

private theorem eval_add (u : ℝ) (xs ys : List ℚ) :
    eval u (add xs ys) = eval u xs + eval u ys := by
  induction xs generalizing ys with
  | nil => simp [add, eval]
  | cons a xs ih =>
    cases ys <;> simp [add, eval, ih] <;> ring

private theorem eval_scale (u : ℝ) (a : ℚ) (xs : List ℚ) :
    eval u (scale a xs) = (a : ℝ) * eval u xs := by
  induction xs with
  | nil => simp [scale, eval]
  | cons b xs ih =>
    simp [scale, eval] at ih ⊢
    rw [ih]
    ring

private theorem eval_mul (u : ℝ) (xs ys : List ℚ) :
    eval u (mul xs ys) = eval u xs * eval u ys := by
  induction xs with
  | nil => simp [mul, eval]
  | cons a xs ih =>
    simp only [mul, eval_add, eval_scale, eval, Rat.cast_zero, zero_add, ih]
    ring

private theorem eval_pow (u : ℝ) (xs : List ℚ) (n : ℕ) :
    eval u (pow xs n) = eval u xs ^ n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih => simp only [pow, pow_succ, eval_mul, ih]

private theorem eval_finSum {n : ℕ} (u : ℝ) (f : Fin n → List ℚ) :
    eval u (finSum f) = ∑ i, eval u (f i) := by
  induction n with
  | zero => simp [finSum, sum, eval]
  | succ n ih =>
    simp only [finSum, List.finRange_succ, List.map_cons, List.map_map, sum, eval_add,
      Fin.sum_univ_succ]
    rw [show eval u (sum ((List.finRange n).map (f ∘ Fin.succ))) =
      ∑ i : Fin n, eval u (f i.succ) from ih (f ∘ Fin.succ)]

private def cornerCoeff (v : Vertex) (i : Fin 7) : List ℚ :=
  if v.val.testBit i.val then [0, 1] else [0]

private theorem eval_cornerCoeff (u : ℝ) (v : Vertex) (i : Fin 7) :
    eval u (cornerCoeff v i) = corner u v i := by
  simp only [cornerCoeff, corner]
  split_ifs <;> simp [eval]

private def transitionCoeff (p : List ℚ) (x y : Bool) : List ℚ :=
  if x = y then add [1] (scale (-1) p) else p

private theorem eval_transitionCoeff (u : ℝ) (p : List ℚ) (x y : Bool) :
    eval u (transitionCoeff p x y) = transition (eval u p) x y := by
  simp only [transitionCoeff, transition]
  split_ifs <;> simp [eval_add, eval_scale, eval] <;> ring

private def termCoeff (f : Character) (v : Vertex) (s : Hidden) : List ℚ :=
  let rate (i : Fin 7) := transitionCoeff (cornerCoeff v i)
  mul (mul (mul (mul (mul (mul
    (rate 0 (bit s 0) (f (tips 0 0)))
    (rate 1 (bit s 0) (f (tips 0 1))))
    (rate 2 (bit s 1) (f (tips 0 2))))
    (rate 3 (bit s 1) (f (tips 0 3))))
    (rate 4 (bit s 2) (f (tips 0 4))))
    (rate 5 (bit s 0) (bit s 2)))
    (rate 6 (bit s 1) (bit s 2))

private theorem eval_termCoeff (u : ℝ) (f : Character) (v : Vertex) (s : Hidden) :
    eval u (termCoeff f v s) = term 0 f (corner u v) s := by
  simp [termCoeff, eval_mul, eval_transitionCoeff, eval_cornerCoeff, term, leftRate, rightRate,
    show leftActive 0 = true by decide, show rightActive 0 = true by decide]

/-- The gap between `u ^ degree / 2` and the actual probability at a vertex. -/
private def gap (degree : ℕ) (f : Character) (v : Vertex) : List ℚ :=
  add (scale (1 / 2) (pow [0, 1] degree)) (scale (-1 / 2) (finSum (termCoeff f v)))

private theorem eval_gap (u : ℝ) (degree : ℕ) (f : Character) (v : Vertex) :
    eval u (gap degree f v) = u ^ degree / 2 - probability 0 f (corner u v) := by
  simp [gap, eval_add, eval_scale, eval_pow, eval, eval_finSum, eval_termCoeff, probability]
  ring

/-- The degree-five Bernstein expression in the same coefficient representation. -/
private def bernstein (c : Fin 6 → ℚ) : List ℚ :=
  finSum (fun i => scale (c i) (mul (pow [0, 2] i.val) (pow [1, -2] (5 - i.val))))

private theorem eval_bernstein (u : ℝ) (c : Fin 6 → ℚ) :
    eval u (bernstein c) = ∑ i, (c i : ℝ) * (2 * u) ^ i.val *
      (1 - 2 * u) ^ (5 - i.val) := by
  simp only [bernstein, eval_finSum, eval_scale, eval_mul, eval_pow, eval]
  apply Finset.sum_congr rfl
  intro i _
  norm_num
  ring

/-- Trailing zeroes give identical encodings to coefficient lists of different lengths. -/
private def pad (xs : List ℚ) : List ℚ := xs ++ List.replicate (8 - xs.length) 0

private theorem eval_append_zeros (u : ℝ) (xs : List ℚ) (n : ℕ) :
    eval u (xs ++ List.replicate n 0) = eval u xs := by
  have h : eval u (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, eval, ih]
  induction xs with
  | nil => simpa [eval] using h
  | cons a xs ih => simp [eval, ih]

private theorem eval_pad (u : ℝ) (xs : List ℚ) : eval u (pad xs) = eval u xs :=
  eval_append_zeros u xs _

end CertificateArithmetic

def cherryCoefficients : Vertex → Fin 6 → ℚ :=
  ![
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (9 / 8), (5 / 8), (1 / 8)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (23 / 16), (7 / 8), (3 / 16)],
    ![0, (1 / 4), 1, (23 / 16), (29 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (23 / 16), (29 / 32), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (7 / 8), (11 / 16), (3 / 16)],
    ![0, 0, (1 / 2), (17 / 16), (13 / 16), (7 / 32)],
    ![0, 0, (1 / 2), (17 / 16), (13 / 16), (7 / 32)],
    ![0, 0, (1 / 2), (17 / 16), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), 1, (3 / 2), 1, (1 / 4)],
    ![0, (1 / 4), (7 / 8), (21 / 16), (29 / 32), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (9 / 8), (5 / 8), (1 / 8)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), (3 / 4), 1, (11 / 16), (3 / 16)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (3 / 4), (9 / 8), (13 / 16), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (3 / 4), (9 / 8), (13 / 16), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (19 / 16), (3 / 4), (3 / 16)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (7 / 8), (5 / 4), (27 / 32), (7 / 32)],
    ![0, (1 / 4), (3 / 4), (19 / 16), (27 / 32), (7 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (3 / 4), (3 / 16)],
    ![0, 0, (1 / 2), (9 / 8), (27 / 32), (7 / 32)],
    ![0, 0, (1 / 2), (9 / 8), (27 / 32), (7 / 32)],
    ![0, 0, (1 / 2), (9 / 8), (27 / 32), (7 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (1 / 4), (3 / 4), (11 / 16), (3 / 16)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), 1, (13 / 16), (7 / 32)],
    ![0, 0, (1 / 4), (11 / 16), (5 / 8), (3 / 16)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), (15 / 16), (25 / 32), (7 / 32)],
    ![0, 0, (3 / 8), 1, (13 / 16), (7 / 32)],
    ![0, 0, (3 / 8), (7 / 8), (11 / 16), (3 / 16)],
    ![0, 0, (1 / 2), (17 / 16), (13 / 16), (7 / 32)],
    ![0, 0, (1 / 2), (17 / 16), (13 / 16), (7 / 32)],
    ![0, 0, (1 / 2), (9 / 8), (27 / 32), (7 / 32)]
  ]

theorem cherry_coefficients_nonnegative :
    ∀ v : Vertex, ∀ i : Fin 6, 0 ≤ cherryCoefficients v i := by
  decide +kernel

private theorem cherry_certificate_matches : ∀ v : Vertex,
    CertificateArithmetic.pad (CertificateArithmetic.gap 1 (pairChar 0 1) v) =
      CertificateArithmetic.pad (CertificateArithmetic.bernstein (cherryCoefficients v)) := by
  decide +kernel

theorem cherry_gap_identity (u : ℝ) (v : Vertex) :
    u / 2 - probability 0 (pairChar 0 1) (corner u v) =
      ∑ i : Fin 6, (cherryCoefficients v i : ℝ) *
        (2 * u) ^ i.val * (1 - 2 * u) ^ (5 - i.val) := by
  have h := congrArg (CertificateArithmetic.eval u) (cherry_certificate_matches v)
  simpa only [CertificateArithmetic.eval_pad, CertificateArithmetic.eval_gap,
    CertificateArithmetic.eval_bernstein, pow_one] using h

theorem cherry_corner_upper {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2)
    (v : Vertex) : probability 0 (pairChar 0 1) (corner u v) ≤ u / 2 := by
  have h2 : 0 ≤ 2 * u := by linarith
  have hrem : 0 ≤ 1 - 2 * u := by linarith
  have hsum : 0 ≤ ∑ i : Fin 6, (cherryCoefficients v i : ℝ) *
      (2 * u) ^ i.val * (1 - 2 * u) ^ (5 - i.val) := by
    apply Finset.sum_nonneg
    intro i _
    have hc : (0 : ℝ) ≤ (cherryCoefficients v i : ℝ) := by
      exact_mod_cast cherry_coefficients_nonnegative v i
    exact mul_nonneg (mul_nonneg hc (pow_nonneg h2 _)) (pow_nonneg hrem _)
  rw [← cherry_gap_identity u v] at hsum
  linarith

def crossCoefficients : Vertex → Fin 6 → ℚ :=
  ![
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (1 / 4), (1 / 16)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (5 / 16), (1 / 4), (1 / 16)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (11 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (3 / 16), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (1 / 4), (1 / 4), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (1 / 4), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 16), (1 / 8), (1 / 16)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (11 / 32), (3 / 32)],
    ![0, 0, 0, (3 / 16), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (1 / 4), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (11 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (3 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, 0, (3 / 16), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (5 / 16), (9 / 32), (3 / 32)],
    ![0, 0, (1 / 8), (1 / 4), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (3 / 8), (3 / 8), (1 / 8)],
    ![0, 0, 0, (3 / 16), (1 / 4), (3 / 32)],
    ![0, 0, (1 / 8), (1 / 4), (1 / 4), (3 / 32)],
    ![0, 0, 0, (1 / 8), (7 / 32), (3 / 32)]
  ]

theorem cross_coefficients_nonnegative :
    ∀ v : Vertex, ∀ i : Fin 6, 0 ≤ crossCoefficients v i := by
  decide +kernel

private theorem cross_certificate_matches : ∀ v : Vertex,
    CertificateArithmetic.pad (CertificateArithmetic.gap 2 (pairChar 0 2) v) =
      CertificateArithmetic.pad (CertificateArithmetic.bernstein (crossCoefficients v)) := by
  decide +kernel

theorem cross_gap_identity (u : ℝ) (v : Vertex) :
    u ^ 2 / 2 - probability 0 (pairChar 0 2) (corner u v) =
      ∑ i : Fin 6, (crossCoefficients v i : ℝ) *
        (2 * u) ^ i.val * (1 - 2 * u) ^ (5 - i.val) := by
  have h := congrArg (CertificateArithmetic.eval u) (cross_certificate_matches v)
  simpa only [CertificateArithmetic.eval_pad, CertificateArithmetic.eval_gap,
    CertificateArithmetic.eval_bernstein] using h

theorem cross_corner_upper {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2)
    (v : Vertex) : probability 0 (pairChar 0 2) (corner u v) ≤ u ^ 2 / 2 := by
  have h2 : 0 ≤ 2 * u := by linarith
  have hrem : 0 ≤ 1 - 2 * u := by linarith
  have hsum : 0 ≤ ∑ i : Fin 6, (crossCoefficients v i : ℝ) *
      (2 * u) ^ i.val * (1 - 2 * u) ^ (5 - i.val) := by
    apply Finset.sum_nonneg
    intro i _
    have hc : (0 : ℝ) ≤ (crossCoefficients v i : ℝ) := by
      exact_mod_cast cross_coefficients_nonnegative v i
    exact mul_nonneg (mul_nonneg hc (pow_nonneg h2 _)) (pow_nonneg hrem _)
  rw [← cross_gap_identity u v] at hsum
  linarith

end BinaryNCM
