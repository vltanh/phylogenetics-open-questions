import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SafeAgglomerationChallenge

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℝ

def DifferentFour {n : ℕ} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def gap {n : ℕ} (D : Matrix n) (a b c d : Fin n) : ℝ :=
  D a b + D c d - max (D a c + D b d) (D a d + D b c)

/-- The triangle and four-point description of nonnegative tree distances. -/
def Additive {n : ℕ} (T : Matrix n) (R : Finset (Fin n)) : Prop :=
  (∀ a ∈ R, T a a = 0) ∧
  (∀ a ∈ R, ∀ b ∈ R, 0 ≤ T a b ∧ T a b = T b a) ∧
  (∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, T a b ≤ T a c + T c b) ∧
  (∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, ∀ d ∈ R, DifferentFour a b c d →
    gap T a b c d ≤ 0)

noncomputable def distance {n : ℕ} (D T : Matrix n) (R : Finset (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ a ∈ R, ∃ b ∈ R, r = |D a b - T a b|}

noncomputable def rho {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ T : Matrix n, Additive T R ∧ r = distance D T R}

def q {n : ℕ} (D : Matrix n) (R : Finset (Fin n)) (a b : Fin n) : ℝ :=
  ((R.card : ℝ) - 2) * D a b - (∑ k ∈ R, D a k) - (∑ k ∈ R, D b k)

/-- Name the merged vertex a and remove b from the active label set. -/
def reduce {n : ℕ} (D : Matrix n) (a b : Fin n) (lambda shift : ℝ) : Matrix n :=
  fun i j =>
    if i = j then 0
    else if i = a then lambda * D a j + (1 - lambda) * D b j + shift
    else if j = a then lambda * D a i + (1 - lambda) * D b i + shift
    else D i j

def ConstantDifference {n : ℕ} (G : Matrix n) (R : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ c : ℝ, ∀ k ∈ (R.erase a).erase b, G a k - G b k = c

def IntervalCertificate {n : ℕ} (D G : Matrix n) (R : Finset (Fin n)) (a b : Fin n)
    (bound lambda : ℝ) : Prop :=
  0 ≤ lambda ∧ lambda ≤ 1 ∧
  (∀ i ∈ (R.erase a).erase b, ∀ j ∈ (R.erase a).erase b, |D i j - G i j| ≤ bound) ∧
  (∀ k ∈ (R.erase a).erase b,
    |lambda * (D a k - G a k) + (1 - lambda) * (D b k - G b k)| ≤ bound)

def ContainsSplit {n : ℕ} (T : Matrix n) (R A : Finset (Fin n)) (beta : ℝ) : Prop :=
  A ⊆ R ∧ 0 < beta ∧ Additive T R ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ R \ A, ∀ d ∈ R \ A, a ≠ b → c ≠ d →
    T a c + T b d = T a d + T b c ∧ T a b + T c d + 2 * beta ≤ T a c + T b d

def Consistent {n : ℕ} (D T : Matrix n) (R A : Finset (Fin n)) (beta : ℝ) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R,
    if (a ∈ A ↔ b ∈ A) then D a b - T a b < beta / 4 else |D a b - T a b| < beta / 4

def witness : Matrix 9 :=
  fun a b =>
    let i := min a.val b.val
    let j := max a.val b.val
    if i = j then 0 else
    if j < 4 then
      if i = 0 ∧ j = 1 then 12 else
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 9 else 10
    else if i < 4 then (if i < 2 then 219/25 else 269/25)
    else 1/50


theorem quartet_lower_bound {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (a b c d : Fin n) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (distinct : DifferentFour a b c d) :
    gap D a b c d / 4 ≤ rho D R :=
  sorry

theorem witness_initial_radius :
    rho witness Finset.univ = 1 ∧
    (∀ a b : Fin 9, a ≠ b → (a, b) ≠ (2, 3) → (a, b) ≠ (3, 2) →
      q witness Finset.univ 2 3 < q witness Finset.univ a b) :=
  sorry

theorem witness_sharp_reduction (lambda : ℝ) (h : 0 ≤ lambda ∧ lambda ≤ 1) :
    rho (reduce witness 2 3 lambda 0) (Finset.univ.erase 3) =
      1 + min lambda (1 - lambda) / 4 :=
  sorry

theorem witness_shift_lower (lambda shift : ℝ) (h : 0 ≤ lambda ∧ lambda ≤ 1) :
    1 + min lambda (1 - lambda) / 4 ≤
      rho (reduce witness 2 3 lambda shift) (Finset.univ.erase 3) :=
  sorry

theorem endpoint_nonexpansive {n : ℕ} (D : Matrix n) (R : Finset (Fin n))
    (symm : ∀ a b, D a b = D b a) (diag : ∀ a, D a a = 0)
    (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (lambda : ℝ) (endp : lambda = 0 ∨ lambda = 1) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R :=
  sorry

theorem reference_collapse {n : ℕ} (G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1) :
    Additive (reduce G a b lambda 0) (R.erase b) :=
  sorry

theorem certified_nonexpansive {n : ℕ} (D G : Matrix n) (R : Finset (Fin n))
    (add : Additive G R) (a b : Fin n) (aR : a ∈ R) (bR : b ∈ R) (ab : a ≠ b)
    (constant : ConstantDifference G R a b)
    (bound lambda : ℝ) (lower : bound ≤ rho D R)
    (cert : IntervalCertificate D G R a b bound lambda) :
    rho (reduce D a b lambda 0) (R.erase b) ≤ rho D R :=
  sorry

theorem protected_split_collapse {n : ℕ} (D T : Matrix n) (R A : Finset (Fin n))
    (beta : ℝ) (split : ContainsSplit T R A beta) (good : Consistent D T R A beta)
    (a b : Fin n) (aA : a ∈ A) (bA : b ∈ A) (ab : a ≠ b)
    (left : 2 ≤ (A.erase b).card) (right : 2 ≤ (R \ A).card)
    (lambda : ℝ) (weight : 0 ≤ lambda ∧ lambda ≤ 1) :
    ∃ T' : Matrix n, ContainsSplit T' (R.erase b) (A.erase b) beta ∧
      Consistent (reduce D a b lambda 0) T' (R.erase b) (A.erase b) beta :=
  sorry

end SafeAgglomerationChallenge
