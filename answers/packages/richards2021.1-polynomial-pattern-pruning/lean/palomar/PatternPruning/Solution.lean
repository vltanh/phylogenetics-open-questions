import Mathlib

/- Source module: PatternPruning.Defs -/
set_option autoImplicit false

namespace PatternPruningChallenge

structure Counts where
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq, Repr

def degree (s : Counts) : ℕ := s.one + s.two + s.three

def emptyCounts : Counts := ⟨0, 0, 0⟩

def plusCounts (s t : Counts) : Counts :=
  ⟨s.one + t.one, s.two + t.two, s.three + t.three⟩

def chargeCounts (g : Fin 4) : Counts :=
  ⟨if g = 1 then 1 else 0, if g = 2 then 1 else 0, if g = 3 then 1 else 0⟩

/-- All six actual unordered nonzero-charge merger types, including zero weights. -/
def rawMoves (s : Counts) : Fin 6 → ℕ × Counts :=
  ![(s.one.choose 2, ⟨s.one - 2, s.two, s.three⟩),
    (s.two.choose 2, ⟨s.one, s.two - 2, s.three⟩),
    (s.three.choose 2, ⟨s.one, s.two, s.three - 2⟩),
    (s.one * s.two, ⟨s.one - 1, s.two - 1, s.three + 1⟩),
    (s.one * s.three, ⟨s.one - 1, s.two + 1, s.three - 1⟩),
    (s.two * s.three, ⟨s.one + 1, s.two - 1, s.three - 1⟩)]

/-- Finite valid count states; the enclosing cube makes finiteness explicit. -/
abbrev State (n : ℕ) :=
  {s : Fin (n+1) × Fin (n+1) × Fin (n+1) //
    s.1.val + s.2.1.val + s.2.2.val ≤ n}

def counts {n : ℕ} (s : State n) : Counts := ⟨s.val.1, s.val.2.1, s.val.2.2⟩

def grade {n : ℕ} (s : State n) : ℕ := degree (counts s)

def ofCounts (n : ℕ) (s : Counts) (h : degree s ≤ n) : State n :=
  ⟨(⟨s.one, by dsimp [degree] at h; omega⟩,
    ⟨s.two, by dsimp [degree] at h; omega⟩,
    ⟨s.three, by dsimp [degree] at h; omega⟩), h⟩

def lambda (c r : ℝ) (k : ℕ) : ℝ := c * (k.choose 2 : ℝ) + r * k

/-- Rows index source count states, columns destination states. -/
noncomputable def generator (n : ℕ) (c r : ℝ) : Matrix (State n) (State n) ℝ :=
  fun s t => (∑ a : Fin 6,
    if (rawMoves (counts s) a).2 = counts t then
      c * ((rawMoves (counts s) a).1 : ℝ) else 0) -
    if s = t then lambda c r (grade s) else 0

abbrev Vec (n : ℕ) := State n → ℝ

noncomputable def evolve (n : ℕ) (c r t : ℝ) : Vec n →ₗ[ℝ] Vec n :=
  Matrix.vecMulLinear (NormedSpace.exp (t • generator n c r))

/-- Coefficients multiply by ordinary convolution; inputs of total degree at
most n never lose any term to the enclosing finite state space. -/
noncomputable def convolve (n : ℕ) (u v : Vec n) : Vec n :=
  fun z => ∑ s : State n, ∑ t : State n,
    if plusCounts (counts s) (counts t) = counts z then u s * v t else 0

def walsh : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

noncomputable def basisCharge (n : ℕ) (g : Fin 4) : Vec n :=
  fun s => if counts s = chargeCounts g then 1 else 0

noncomputable def observation (n : ℕ) (x : Fin 4) : Vec n :=
  ∑ g : Fin 4, (walsh g x / 4) • basisCharge n g

/-- Finite first-event recurrence above the species-tree root. -/
noncomputable def rootMoment (c r : ℝ) : ℕ → Counts → ℝ
  | 0, s => if degree s = 0 then 1 else 0
  | fuel+1, s => if degree s = 0 then 1 else
      (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
        rootMoment c r fuel (rawMoves s a).2) / lambda c r (degree s)

noncomputable def rootEvaluation (n : ℕ) (c r : ℝ) (v : Vec n) : ℝ :=
  ∑ s : State n, v s * rootMoment c r n (counts s)

/-- Unary population edges and binary species divergences, with leaf observations. -/
inductive Tree where
  | leaf (x : Fin 4)
  | fork (left right : Tree)
  | edge (c r duration : ℝ) (child : Tree)

def leafCount : Tree → ℕ
  | .leaf _ => 1
  | .fork l r => leafCount l + leafCount r
  | .edge _ _ _ child => leafCount child

noncomputable def prune (n : ℕ) : Tree → Vec n
  | .leaf x => observation n x
  | .fork l r => convolve n (prune n l) (prune n r)
  | .edge c r t child => evolve n c r t (prune n child)

end PatternPruningChallenge

/- Source module: PatternPruning.Generator -/
set_option autoImplicit false

namespace PatternPruningChallenge

theorem counts_injective {n : ℕ} : Function.Injective (@counts n) := by
  intro s t h
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Counts.one h))
    (Prod.ext (Fin.ext (congrArg Counts.two h)) (Fin.ext (congrArg Counts.three h)))

@[simp] theorem counts_ofCounts (n : ℕ) (s : Counts) (h : degree s ≤ n) :
    counts (ofCounts n s h) = s := by cases s; rfl

theorem grade_le {n : ℕ} (s : State n) : grade s ≤ n := s.property

theorem state_card_le (n : ℕ) : Fintype.card (State n) ≤ (n+1)^3 := by
  calc
    Fintype.card (State n) ≤
        Fintype.card (Fin (n+1) × Fin (n+1) × Fin (n+1)) := Fintype.card_subtype_le _
    _ = (n+1)^3 := by simp; ring

theorem degree_plus (s t : Counts) :
    degree (plusCounts s t) = degree s + degree t := by
  simp only [degree, plusCounts]
  omega

/-- Each merger with nonzero multiplicity removes one or two nonzero charges. -/
theorem move_lowers (s : Counts) (a : Fin 6)
    (h : 0 < (rawMoves s a).1) : degree (rawMoves s a).2 < degree s := by
  fin_cases a
  · simp only [rawMoves, Matrix.cons_val_zero] at h ⊢
    have htwo : 2 ≤ s.one := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have htwo : 2 ≤ s.two := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    have htwo : 2 ≤ s.three := Nat.choose_ne_zero_iff.mp (ne_of_gt h)
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    dsimp [degree]
    omega
  · norm_num [rawMoves] at h ⊢
    dsimp [degree]
    omega

/-- The six merger multiplicities account for every unordered pair. -/
theorem sum_move_weights (s : Counts) :
    (∑ a : Fin 6, ((rawMoves s a).1 : ℝ)) = ((degree s).choose 2 : ℝ) := by
  simp [rawMoves, Fin.sum_univ_succ, degree, Nat.cast_choose_two]
  ring

theorem lambda_succ (c r : ℝ) (k : ℕ) :
    lambda c r (k+1) = lambda c r k + c*k + r := by
  simp [lambda, Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem lambda_strictMono (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    StrictMono (lambda c r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [lambda_succ]
  have hmul : 0 ≤ c*(k : ℝ) := mul_nonneg hc (Nat.cast_nonneg k)
  linarith

theorem generator_diagonal (n : ℕ) (c r : ℝ) (s : State n) :
    generator n c r s s = -lambda c r (grade s) := by
  have hz : ∀ a : Fin 6,
      (if (rawMoves (counts s) a).2 = counts s then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) = 0 := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      have hne : (rawMoves (counts s) a).2 ≠ counts s := by
        intro heq
        rw [heq] at hlow
        exact (lt_irrefl _ hlow)
      simp [hne]
  simp [generator, hz]

theorem generator_upper_zero (n : ℕ) (c r : ℝ) (s t : State n)
    (hne : s ≠ t) (hle : grade s ≤ grade t) : generator n c r s t = 0 := by
  have hz : ∀ a : Fin 6,
      (if (rawMoves (counts s) a).2 = counts t then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) = 0 := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      have hne' : (rawMoves (counts s) a).2 ≠ counts t := by
        intro heq
        rw [heq] at hlow
        exact (not_lt_of_ge hle hlow)
      simp [hne']
  simp [generator, hne, hz]

theorem generator_offdiag_nonneg (n : ℕ) (c r : ℝ) (hc : 0 ≤ c)
    (s t : State n) (hne : s ≠ t) : 0 ≤ generator n c r s t := by
  simp only [generator, if_neg hne, sub_zero]
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> positivity

theorem sum_generator_row (n : ℕ) (c r : ℝ) (s : State n) :
    (∑ t : State n, generator n c r s t) = -r * grade s := by
  have hmove : ∀ a : Fin 6,
      (∑ t : State n, if (rawMoves (counts s) a).2 = counts t then
        c * ((rawMoves (counts s) a).1 : ℝ) else 0) =
        c * ((rawMoves (counts s) a).1 : ℝ) := by
    intro a
    by_cases hw : (rawMoves (counts s) a).1 = 0
    · simp [hw]
    · have hlow := move_lowers (counts s) a (Nat.pos_of_ne_zero hw)
      let z : State n := ofCounts n (rawMoves (counts s) a).2
        (Nat.le_trans (Nat.le_of_lt hlow) (grade_le s))
      have hz : counts z = (rawMoves (counts s) a).2 := counts_ofCounts _ _ _
      have heq : ∀ t : State n,
          (rawMoves (counts s) a).2 = counts t ↔ t = z := by
        intro t
        rw [← hz]
        exact ⟨fun h => (counts_injective h).symm, fun h => by rw [h]⟩
      simp [heq]
  simp only [generator, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [hmove]
  rw [← Finset.mul_sum, sum_move_weights]
  simp [lambda, grade]

end PatternPruningChallenge

/- Source module: PatternPruning.Filtration -/
set_option autoImplicit false

namespace PatternPruningChallenge

open scoped Matrix

noncomputable def degreeProduct («λ» : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X + Polynomial.C («λ» 0)
  | k+1 => (Polynomial.X + Polynomial.C («λ» (k+1))) * degreeProduct «λ» k

theorem degreeProduct_eq_range («λ» : ℕ → ℝ) (n : ℕ) :
    degreeProduct «λ» n = ∏ k ∈ Finset.range (n+1),
      (Polynomial.X + Polynomial.C («λ» k)) := by
  induction n with
  | zero => simp [degreeProduct]
  | succ n ih =>
      simp only [degreeProduct, ih, Finset.prod_range_succ, mul_comm]

theorem degreeProduct_eq_fin («λ» : ℕ → ℝ) (n : ℕ) :
    degreeProduct «λ» n = ∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C («λ» k)) := by
  rw [degreeProduct_eq_range, Finset.prod_range]

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Killing the top diagonal grade lowers the support by one entire level. -/
theorem shifted_support_lowers (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (k : ℕ) (v : ι → ℝ) (hv : ∀ i, k < d i → v i = 0) :
    ∀ i, k ≤ d i → (v ᵥ* (Q + «λ» k • (1 : Matrix ι ι ℝ))) i = 0 := by
  intro i hi
  have hsum : (∑ j, v j * Q j i) = v i * Q i i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_cases hj : k < d j
      · rw [hv j hj, zero_mul]
      · rw [hupper j i hji (by omega), mul_zero]
    · simp
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
  change (∑ j, v j * Q j i) + «λ» k * v i = 0
  rw [hsum, hdiag]
  by_cases hik : d i = k
  · rw [hik]
    ring
  · rw [hv i (by omega)]
    ring

/-- Degree n+1, rather than the cubic state-space dimension, suffices. -/
theorem vecMul_degreeProduct_zero (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (v : ι → ℝ) (hv : ∀ i, n < d i → v i = 0) :
    v ᵥ* Polynomial.aeval Q (degreeProduct «λ» n) = 0 := by
  induction n generalizing v with
  | zero =>
      have hlower := shifted_support_lowers Q d «λ» hdiag hupper 0 v hv
      have hshift : Polynomial.aeval Q (degreeProduct «λ» 0) =
          Q + «λ» 0 • (1 : Matrix ι ι ℝ) := by
        simp [degreeProduct, Algebra.algebraMap_eq_smul_one]
      rw [hshift]
      funext i
      exact hlower i (Nat.zero_le _)
  | succ n ih =>
      have hlower := shifted_support_lowers Q d «λ» hdiag hupper (n+1) v hv
      have hshift : Polynomial.aeval Q
          (Polynomial.X + Polynomial.C («λ» (n+1))) =
          Q + «λ» (n+1) • (1 : Matrix ι ι ℝ) := by
        simp [Algebra.algebraMap_eq_smul_one]
      simp only [degreeProduct, map_mul, hshift]
      rw [← Matrix.vecMul_vecMul]
      apply ih
      intro i hi
      exact hlower i (by omega)

theorem graded_annihilator (Q : Matrix ι ι ℝ) (d : ι → ℕ) («λ» : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -«λ» (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (hd : ∀ i, d i ≤ n) :
    Polynomial.aeval Q (∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C («λ» k))) = 0 := by
  rw [← degreeProduct_eq_fin]
  apply Matrix.ext_of_single_vecMul
  intro i
  rw [Matrix.vecMul_zero]
  apply vecMul_degreeProduct_zero Q d «λ» hdiag hupper n
  intro j hj
  exact (not_lt_of_ge (hd j) hj).elim

end General

/-- The actual six-transition JC charged-coalescent generator satisfies the
small annihilating polynomial used by the exact edge algorithm. -/
theorem generator_annihilator (n : ℕ) (c r : ℝ) :
    Polynomial.aeval (generator n c r)
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C (lambda c r k))) = 0 := by
  exact graded_annihilator (generator n c r) grade (lambda c r)
    (generator_diagonal n c r) (generator_upper_zero n c r) n grade_le

end PatternPruningChallenge

/- Source module: PatternPruning.Spectral -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open scoped BigOperators

/-- Multiplying a Lagrange basis polynomial by its missing linear factor
recovers a scalar multiple of the nodal polynomial. -/
theorem linear_mul_lagrange_basis {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (i : ι) (hi : i ∈ s) :
    (Polynomial.X - Polynomial.C (v i)) * Lagrange.basis s v i =
      Polynomial.C (Lagrange.nodalWeight s v i) * Lagrange.nodal s v := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi,
    Lagrange.nodal_eq_mul_nodal_erase hi]
  ring

section Algebra

variable {A ι : Type*} [Ring A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem sum_lagrange_evaluations (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v) :
    (∑ i, Polynomial.aeval Q (Lagrange.basis Finset.univ v i)) = 1 := by
  have h := congrArg (Polynomial.aeval Q)
    (Lagrange.sum_basis (s := Finset.univ) (v := v)
      hv.injOn Finset.univ_nonempty)
  simpa only [map_sum, map_one] using h

/-- The evaluated Lagrange factors are right eigenvectors for multiplication
by Q. No choice of eigenbasis or diagonalization is assumed. -/
theorem lagrange_evaluation_eigen (Q : A) (v : ι → ℝ)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (i : ι) :
    Q * Polynomial.aeval Q (Lagrange.basis Finset.univ v i) =
      v i • Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  have h := congrArg (Polynomial.aeval Q)
    (linear_mul_lagrange_basis Finset.univ v i (Finset.mem_univ i))
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    hzero, mul_zero] at h
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, sub_eq_zero] at h
  exact h

end Algebra

section Exponential

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℚ A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exponentiation preserves the scalar intertwining relation. -/
theorem exp_mul_of_eigen (Q P : A) (x t : ℝ) (hQP : Q * P = x • P) :
    NormedSpace.exp (t • Q) * P = Real.exp (t * x) • P := by
  have h : SemiconjBy P (algebraMap ℝ A (t * x)) (t • Q) := by
    change P * algebraMap ℝ A (t * x) = (t • Q) * P
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, hQP, smul_smul]
  have he := h.exp_right
  change P * NormedSpace.exp (algebraMap ℝ A (t * x)) =
    NormedSpace.exp (t • Q) * P at he
  rw [← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := A),
    ← Real.exp_eq_exp_ℝ] at he
  simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] using he.symm

/-- A square-free annihilating polynomial yields an exact finite exponential
formula. This proves equality to the actual analytic exponential. -/
theorem exp_eq_lagrange_sum (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (t * v i) •
        Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  calc
    NormedSpace.exp (t • Q) = NormedSpace.exp (t • Q) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (t • Q) *
        ∑ i, Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
      rw [sum_lagrange_evaluations Q v hv]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact exp_mul_of_eigen Q _ (v i) t (lagrange_evaluation_eigen Q v hzero i)

end Exponential

/-- The degree-n polynomial used to propagate a population edge. -/
def spectralPolynomial (n : ℕ) («λ» : Fin (n+1) → ℝ) (t : ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (Real.exp (-«λ» i * t)) *
    Lagrange.basis Finset.univ (fun j => -«λ» j) i

theorem spectralPolynomial_natDegree_le (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ») (t : ℝ) :
    (spectralPolynomial n «λ» t).natDegree ≤ n := by
  have hv : Function.Injective (fun j => -«λ» j) := by
    intro i j h
    exact «hλ» (neg_injective h)
  unfold spectralPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc
    _ ≤ (Lagrange.basis Finset.univ (fun j => -«λ» j) i).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ = n := by
      rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i)]
      simp

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem matrix_exp_eq_lagrange_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ»)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C («λ» k))) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (-«λ» i * t) • Polynomial.aeval Q
        (Lagrange.basis Finset.univ (fun j => -«λ» j) i) := by
  have hv : Function.Injective (fun j => -«λ» j) := by
    intro i j h
    exact «hλ» (neg_injective h)
  have hz : Polynomial.aeval Q
      (Lagrange.nodal Finset.univ (fun j => -«λ» j)) = 0 := by
    simpa only [Lagrange.nodal, map_neg, sub_neg_eq_add] using hzero
  have h := exp_eq_lagrange_sum Q (fun j => -«λ» j) hv hz t
  have hscalar (i : Fin (n+1)) : t * -«λ» i = -«λ» i * t := mul_comm _ _
  simpa only [hscalar] using h

/-- The exact edge operator is polynomial evaluation, with n+1 scalar
exponentials. Sparse Horner application need not form a dense matrix. -/
theorem spectralPolynomial_evaluates_to_exp {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) («λ» : Fin (n+1) → ℝ)
    («hλ» : Function.Injective «λ»)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C («λ» k))) = 0) (t : ℝ) :
    Polynomial.aeval Q (spectralPolynomial n «λ» t) = NormedSpace.exp (t • Q) := by
  rw [matrix_exp_eq_lagrange_sum Q n «λ» «hλ» hzero t]
  simp only [spectralPolynomial, map_sum, map_mul, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end

end PatternPruningChallenge

/- Source module: PatternPruning.Pruning -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable def sumTerms (n : ℕ) (terms : List (ℝ × Vec n)) : Vec n :=
  (terms.map (fun a => a.1 • a.2)).sum

/-- The uncompressed inverse-Fourier expansion: four choices at every leaf,
the actual population semigroup on edges, and charge union at divergences. -/
noncomputable def expansion (n : ℕ) : Tree → List (ℝ × Vec n)
  | .leaf x => List.ofFn (fun g : Fin 4 => (walsh g x / 4, basisCharge n g))
  | .fork l r => (expansion n l).flatMap fun a => (expansion n r).map fun b =>
      (a.1*b.1, convolve n a.2 b.2)
  | .edge c r t child => (expansion n child).map fun a => (a.1, evolve n c r t a.2)

theorem convolve_add_left (n : ℕ) (u v w : Vec n) :
    convolve n (u+v) w = convolve n u w + convolve n v w := by
  funext z
  simp only [convolve, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_add_right (n : ℕ) (u v w : Vec n) :
    convolve n u (v+w) = convolve n u v + convolve n u w := by
  funext z
  simp only [convolve, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_smul_left (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n (a • u) v = a • convolve n u v := by
  funext z
  simp only [convolve, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_smul_right (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n u (a • v) = a • convolve n u v := by
  funext z
  simp only [convolve, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

@[simp] theorem convolve_zero_left (n : ℕ) (v : Vec n) : convolve n 0 v = 0 := by
  funext z
  simp [convolve]

@[simp] theorem convolve_zero_right (n : ℕ) (v : Vec n) : convolve n v 0 = 0 := by
  funext z
  simp [convolve]

@[simp] theorem sumTerms_nil (n : ℕ) : sumTerms n [] = 0 := rfl

@[simp] theorem sumTerms_cons (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (a :: l) = a.1 • a.2 + sumTerms n l := by
  simp [sumTerms]

theorem sumTerms_append (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l ++ r) = sumTerms n l + sumTerms n r := by
  simp [sumTerms, List.map_append, List.sum_append]

theorem sumTerms_edge (n : ℕ) (L : Vec n →ₗ[ℝ] Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun a => (a.1, L a.2)) = L (sumTerms n l) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sumTerms_fixed_fork (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (a.1 • a.2) (sumTerms n l) := by
  induction l with
  | nil => simp
  | cons b l ih =>
      simp only [List.map_cons, sumTerms_cons, ih, convolve_add_right,
        convolve_smul_left, convolve_smul_right, smul_smul, mul_comm]

theorem sumTerms_fork (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l.flatMap fun a => r.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (sumTerms n l) (sumTerms n r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, sumTerms_append, sumTerms_fixed_fork, ih,
        sumTerms_cons, convolve_add_left]

/-- Pruning computes the entire inverse-Fourier sum without expanding its
exponentially many leaf-charge assignments. -/
theorem prune_eq_expansion (n : ℕ) (T : Tree) :
    prune n T = sumTerms n (expansion n T) := by
  induction T with
  | leaf x => simp [prune, expansion, sumTerms, observation, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
  | fork l r hl hr => rw [prune, hl, hr, expansion, sumTerms_fork]
  | edge c r t child h => rw [prune, h, expansion, sumTerms_edge]

theorem rootEvaluation_sumTerms (n : ℕ) (c r : ℝ) (l : List (ℝ × Vec n)) :
    rootEvaluation n c r (sumTerms n l) =
      (l.map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  induction l with
  | nil => simp [rootEvaluation]
  | cons a l ih =>
      simp only [sumTerms_cons, List.map_cons, List.sum_cons]
      rw [← ih]
      simp only [rootEvaluation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

theorem site_probability_eq_expansion (n : ℕ) (c r : ℝ) (T : Tree) :
    rootEvaluation n c r (prune n T) =
      ((expansion n T).map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  rw [prune_eq_expansion, rootEvaluation_sumTerms]

theorem flatMap_map_length {α β γ : Type*} (l : List α) (r : List β) (f : α → β → γ) :
    (l.flatMap fun a => r.map (f a)).length = l.length*r.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem expansion_length (n : ℕ) (T : Tree) :
    (expansion n T).length = 4^(leafCount T) := by
  induction T with
  | leaf x => simp [expansion, leafCount]
  | fork l r hl hr => rw [expansion, flatMap_map_length, hl, hr, leafCount, pow_add]
  | edge c r t child h => simpa [expansion, leafCount] using h

end PatternPruningChallenge

/- Source module: PatternPruning.Bridge -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open scoped BigOperators Matrix

theorem lambda_nonneg (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ lambda c r k := by
  unfold lambda
  positivity

theorem lambda_pos (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    0 < lambda c r k := by
  have hterm : 0 < r * (k : ℝ) := mul_pos hr (Nat.cast_pos.mpr hk)
  have hother : 0 ≤ c * (k.choose 2 : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  dsimp [lambda]
  linarith

theorem finite_lambda_injective (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    Function.Injective (fun k : Fin (n+1) => lambda c r k) := by
  intro i j hij
  apply Fin.ext
  exact (lambda_strictMono c r hc hr).injective hij

/-- This applies the spectral interpolation theorem to the actual six-move
charged-coalescent generator; an annihilator is not a hypothesis. -/
theorem actual_generator_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) :
    Polynomial.aeval (generator n c r)
      (spectralPolynomial n (fun k => lambda c r k) t) =
      NormedSpace.exp (t • generator n c r) := by
  exact spectralPolynomial_evaluates_to_exp (generator n c r) n
    (fun k => lambda c r k) (finite_lambda_injective n c r hc hr)
    (generator_annihilator n c r) t

noncomputable def projector (n : ℕ) (c r : ℝ) (k : Fin (n+1)) :
    Matrix (State n) (State n) ℝ :=
  Polynomial.aeval (generator n c r)
    (Lagrange.basis Finset.univ (fun j : Fin (n+1) => -lambda c r j) k)

theorem actual_edge_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) (v : Vec n) :
    evolve n c r t v =
      ∑ k : Fin (n+1), Real.exp (-lambda c r k * t) •
        (v ᵥ* projector n c r k) := by
  simp only [evolve, Matrix.vecMulLinear_apply]
  rw [matrix_exp_eq_lagrange_sum (generator n c r) n
    (fun k => lambda c r k) (finite_lambda_injective n c r hc hr)
    (generator_annihilator n c r) t, Matrix.vecMul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Matrix.vecMul_smul _ _ _

/-- Fuel equal to the count bound is sufficient: every positive transition
strictly lowers the number of nonzero charges. -/
theorem rootMoment_succ_stable (c r : ℝ) (fuel : ℕ) (s : Counts)
    (hs : degree s ≤ fuel) :
    rootMoment c r fuel s = rootMoment c r (fuel+1) s := by
  induction fuel generalizing s with
  | zero =>
      have hz : degree s = 0 := Nat.eq_zero_of_le_zero hs
      simp [rootMoment, hz]
  | succ fuel ih =>
      by_cases hz : degree s = 0
      · simp [rootMoment, hz]
      · conv_lhs => rw [rootMoment, if_neg hz]
        conv_rhs => rw [rootMoment, if_neg hz]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        by_cases hw : (rawMoves s a).1 = 0
        · simp [hw]
        · rw [ih (rawMoves s a).2 (by
            have hlow := move_lowers s a (Nat.pos_of_ne_zero hw)
            omega)]

theorem rootMoment_recurrence (c r : ℝ) (n : ℕ) (s : Counts)
    (hs : degree s ≤ n) (hpos : 0 < degree s) :
    rootMoment c r n s =
      (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
        rootMoment c r n (rawMoves s a).2) / lambda c r (degree s) := by
  rw [rootMoment_succ_stable c r n s hs]
  simp only [rootMoment, if_neg (Nat.ne_of_gt hpos)]

end

end PatternPruningChallenge

/- Source module: PatternPruning.RootBounds -/
set_option autoImplicit false

namespace PatternPruningChallenge

open scoped BigOperators

/-- The actual finite ancestral recurrence stays in [0,1], including at
insufficient fuel. At sufficient fuel, Bridge proves its stability. -/
theorem rootMoment_bounds (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (fuel : ℕ) (s : Counts) :
    0 ≤ rootMoment c r fuel s ∧ rootMoment c r fuel s ≤ 1 := by
  induction fuel generalizing s with
  | zero =>
      by_cases hz : degree s = 0 <;> simp [rootMoment, hz]
  | succ fuel ih =>
      by_cases hz : degree s = 0
      · simp [rootMoment, hz]
      · have «hλ» := lambda_pos c r hc hr (degree s) (Nat.pos_of_ne_zero hz)
        have hnum : 0 ≤ ∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
            rootMoment c r fuel (rawMoves s a).2 := by
          apply Finset.sum_nonneg
          intro a _
          exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (ih _).1
        have hupper : (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
            rootMoment c r fuel (rawMoves s a).2) ≤ lambda c r (degree s) := by
          calc
            _ ≤ ∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) := by
              apply Finset.sum_le_sum
              intro a _
              exact mul_le_of_le_one_right (mul_nonneg hc (Nat.cast_nonneg _)) (ih _).2
            _ = c * ((degree s).choose 2 : ℝ) := by
              rw [← Finset.mul_sum, sum_move_weights]
            _ ≤ lambda c r (degree s) := by
              exact le_add_of_nonneg_right (mul_nonneg hr.le (Nat.cast_nonneg _))
        simp only [rootMoment, if_neg hz]
        exact ⟨div_nonneg hnum «hλ».le, (div_le_one «hλ»).mpr hupper⟩

end PatternPruningChallenge

/- Source module: PatternPruning.Support -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open scoped Matrix BigOperators

def degreeSupported {n : ℕ} (k : ℕ) (v : Vec n) : Prop :=
  ∀ s, k < grade s → v s = 0

theorem generator_preserves_support (n : ℕ) (c r : ℝ) (k : ℕ)
    (v : Vec n) (hv : degreeSupported k v) :
    degreeSupported k (v ᵥ* generator n c r) := by
  intro t ht
  change (∑ s, v s * generator n c r s t) = 0
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : k < grade s
  · rw [hv s hs, zero_mul]
  · have hne : s ≠ t := by intro h; subst s; omega
    rw [generator_upper_zero n c r s t hne (by omega), mul_zero]

theorem generator_power_preserves_support (n : ℕ) (c r : ℝ) (k m : ℕ)
    (v : Vec n) (hv : degreeSupported k v) :
    degreeSupported k (v ᵥ* (generator n c r)^m) := by
  induction m with
  | zero => simpa only [pow_zero, Matrix.vecMul_one] using hv
  | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact generator_preserves_support n c r k _ ih

theorem generator_polynomial_preserves_support (n : ℕ) (c r : ℝ) (k : ℕ)
    (v : Vec n) (hv : degreeSupported k v) (p : Polynomial ℝ) :
    degreeSupported k (v ᵥ* Polynomial.aeval (generator n c r) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Matrix.vecMul_add]
      intro s hs
      change (v ᵥ* Polynomial.aeval (generator n c r) p) s +
        (v ᵥ* Polynomial.aeval (generator n c r) q) s = 0
      rw [hp s hs, hq s hs, zero_add]
  | monomial m a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Matrix.vecMul_smul]
      intro s hs
      change a * (v ᵥ* (generator n c r)^m) s = 0
      rw [generator_power_preserves_support n c r k m v hv s hs, mul_zero]

theorem evolve_preserves_support (n : ℕ) (c r t : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (v : Vec n)
    (hv : degreeSupported k v) : degreeSupported k (evolve n c r t v) := by
  simp only [evolve, Matrix.vecMulLinear_apply]
  rw [← actual_generator_spectral n c r hc hr t]
  exact generator_polynomial_preserves_support n c r k v hv _

theorem charge_degree_le_one (g : Fin 4) : degree (chargeCounts g) ≤ 1 := by
  fin_cases g <;> norm_num [chargeCounts, degree]

theorem observation_support (n : ℕ) (x : Fin 4) :
    degreeSupported 1 (observation n x) := by
  intro s hs
  simp only [observation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro g _
  have hne : counts s ≠ chargeCounts g := by
    intro h
    have hdeg := charge_degree_le_one g
    rw [← h] at hdeg
    change degree (counts s) > 1 at hs
    omega
  simp only [basisCharge, if_neg hne, mul_zero]

theorem convolve_support (n a b : ℕ) (u v : Vec n)
    (hu : degreeSupported a u) (hv : degreeSupported b v) :
    degreeSupported (a+b) (convolve n u v) := by
  intro z hz
  unfold convolve
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  by_cases hs : a < grade s
  · simp only [hu s hs, zero_mul, ite_self]
  · by_cases ht : b < grade t
    · simp only [hv t ht, mul_zero, ite_self]
    · have hne : plusCounts (counts s) (counts t) ≠ counts z := by
        intro he
        have hd := congrArg degree he
        rw [degree_plus] at hd
        change grade s + grade t = grade z at hd
        omega
      exact if_neg hne

def TreePositiveRates : Tree → Prop
  | .leaf _ => True
  | .fork l r => TreePositiveRates l ∧ TreePositiveRates r
  | .edge c r _ child => 0 ≤ c ∧ 0 < r ∧ TreePositiveRates child

/-- The actual pruned vector never has degree exceeding its subtree's
number of observed leaves, even in a larger enclosing state space. -/
theorem prune_support (n : ℕ) (T : Tree) (hT : TreePositiveRates T) :
    degreeSupported (leafCount T) (prune n T) := by
  revert hT
  induction T with
  | leaf x => intro _; exact observation_support n x
  | fork l r hl hr =>
      intro hT
      exact convolve_support n (leafCount l) (leafCount r)
        (prune n l) (prune n r) (hl hT.1) (hr hT.2)
  | edge c r t child ih =>
      intro hT
      exact evolve_preserves_support n c r t hT.1 hT.2.1
        (leafCount child) (prune n child) (ih hT.2.2)

/-- No nonzero convolution term is lost when the enclosing capacity is at
least the sum of the two subtree capacities. -/
theorem convolution_has_no_truncation (n a b : ℕ) (hab : a+b ≤ n)
    (u v : Vec n) (hu : degreeSupported a u) (hv : degreeSupported b v)
    (s t : State n) (hus : u s ≠ 0) (hvt : v t ≠ 0) :
    ∃ z : State n, counts z = plusCounts (counts s) (counts t) := by
  have hs : grade s ≤ a := by
    by_contra h
    exact hus (hu s (by omega))
  have ht : grade t ≤ b := by
    by_contra h
    exact hvt (hv t (by omega))
  have hd : degree (plusCounts (counts s) (counts t)) ≤ n := by
    rw [degree_plus]
    change grade s + grade t ≤ n
    omega
  exact ⟨ofCounts n (plusCounts (counts s) (counts t)) hd,
    counts_ofCounts n (plusCounts (counts s) (counts t)) hd⟩

end

end PatternPruningChallenge

/- Source module: PatternPruning.Cost -/
set_option autoImplicit false

namespace PatternPruningChallenge

/-- The branching shape of an ordinary species tree. Population propagation
is charged once per vertex, including an optional stem above the root. -/
inductive CostShape where
  | leaf
  | fork (left right : CostShape)

namespace CostShape

def leaves : CostShape → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def vertices : CostShape → ℕ
  | .leaf => 1
  | .fork l r => vertices l + vertices r + 1

/-- Cubic count vectors give a convolution envelope a^3 b^3. -/
def forkWork : CostShape → ℕ
  | .leaf => 0
  | .fork l r => forkWork l + forkWork r + leaves l ^ 3 * leaves r ^ 3

/-- Sparse degree-n Horner propagation costs O(n^4) per population edge. -/
def fourthWork : CostShape → ℕ
  | .leaf => 1
  | .fork l r => fourthWork l + fourthWork r + (leaves l + leaves r) ^ 4

theorem leaves_positive (T : CostShape) : 0 < leaves T := by
  induction T with
  | leaf => simp [leaves]
  | fork l r hl hr => simp only [leaves]; omega

theorem vertices_identity (T : CostShape) : vertices T + 1 = 2 * leaves T := by
  induction T with
  | leaf => norm_num [vertices, leaves]
  | fork l r hl hr => simp only [vertices, leaves]; omega

theorem sixth_power_cross (a b : ℕ) :
    a ^ 6 + b ^ 6 + 20 * (a ^ 3 * b ^ 3) ≤ (a + b) ^ 6 := by
  calc
    _ ≤ a ^ 6 + b ^ 6 + 20 * (a ^ 3 * b ^ 3) +
        (6*a^5*b + 15*a^4*b^2 + 15*a^2*b^4 + 6*a*b^5) := Nat.le_add_right _ _
    _ = _ := by ring

/-- The expensive convolutions telescope across the tree. -/
theorem forkWork_bound (T : CostShape) :
    20 * forkWork T + leaves T ≤ leaves T ^ 6 := by
  induction T with
  | leaf => norm_num [forkWork, leaves]
  | fork l r hl hr =>
      have hc := sixth_power_cross (leaves l) (leaves r)
      simp only [forkWork, leaves]
      nlinarith

theorem fourthWork_bound_aux (T : CostShape) (N : ℕ) (hN : leaves T ≤ N) :
    fourthWork T ≤ vertices T * N ^ 4 := by
  induction T generalizing N with
  | leaf =>
      simp only [leaves] at hN
      simpa only [fourthWork, vertices, one_mul, one_pow] using pow_le_pow_left' hN 4
  | fork l r hl hr =>
      have hlN : leaves l ≤ N := by simp only [leaves] at hN; omega
      have hrN : leaves r ≤ N := by simp only [leaves] at hN; omega
      have hp := pow_le_pow_left' hN 4
      have hleft := hl N hlN
      have hright := hr N hrN
      simp only [leaves] at hp
      simp only [fourthWork, vertices]
      nlinarith

theorem fourthWork_bound (T : CostShape) : fourthWork T ≤ 2 * leaves T ^ 6 := by
  have h := fourthWork_bound_aux T (leaves T) le_rfl
  have hn := vertices_identity T
  have hp : leaves T ^ 5 ≤ leaves T ^ 6 :=
    pow_le_pow_right₀ (leaves_positive T) (by norm_num)
  calc
    fourthWork T ≤ vertices T * leaves T ^ 4 := h
    _ ≤ (2 * leaves T) * leaves T ^ 4 := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 * leaves T ^ 5 := by ring
    _ ≤ 2 * leaves T ^ 6 := Nat.mul_le_mul_left 2 hp

/-- Constants for individual arithmetic updates are independent of n. -/
theorem normalized_work_bound (T : CostShape) :
    forkWork T + fourthWork T ≤ 3 * leaves T ^ 6 := by
  have hf := forkWork_bound T
  have he := fourthWork_bound T
  omega

end CostShape

theorem cubic_vector_bound (n : ℕ) (hn : 0 < n) : (n+1)^3 ≤ 8*n^3 := by
  have h : n+1 ≤ 2*n := by omega
  calc
    (n+1)^3 ≤ (2*n)^3 := pow_le_pow_left' h 3
    _ = 8*n^3 := by ring

theorem sum_cubes_le_cube_sum (sizes : List ℕ) :
    (sizes.map (fun n => n^3)).sum ≤ sizes.sum^3 := by
  induction sizes with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        a^3 + (l.map (fun n => n^3)).sum ≤ a^3 + l.sum^3 := Nat.add_le_add_left ih _
        _ ≤ a^3 + l.sum^3 + (3*a^2*l.sum + 3*a*l.sum^2) := Nat.le_add_right _ _
        _ = (a+l.sum)^3 := by ring

/-- Completed siblings retained during depth-first evaluation have disjoint
leaf sets. Their cubic capacities sum to at most the total cubic capacity. -/
theorem retained_subtree_capacity (sizes : List ℕ) (n : ℕ) (h : sizes.sum ≤ n) :
    (sizes.map (fun m => m^3)).sum ≤ n^3 :=
  (sum_cubes_le_cube_sum sizes).trans (pow_le_pow_left' h 3)

end PatternPruningChallenge

/- Source module: PatternPruning.Laplace -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open MeasureTheory
open scoped BigOperators

def waitKernel (γ w t : ℝ) : ℝ := γ * Real.exp (-(γ + w) * t)

theorem waitKernel_integrable (γ w : ℝ) (hγ : 0 < γ) (hw : 0 ≤ w) :
    IntegrableOn (waitKernel γ w) (Set.Ioi 0) := by
  exact (integrableOn_exp_mul_Ioi (a := -(γ + w)) (by linarith) 0).const_mul γ

/-- The exact Laplace transform, proved as an actual improper integral. -/
theorem waitKernel_integral (γ w : ℝ) (hγ : 0 < γ) (hw : 0 ≤ w) :
    (∫ t : ℝ in Set.Ioi 0, waitKernel γ w t) = γ / (γ + w) := by
  unfold waitKernel
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(γ + w) < 0)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

variable {ι : Type*} [Fintype ι]

def positiveOrthant : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))

def priorDensity (γ t : ι → ℝ) : ℝ :=
  ∏ j, γ j * Real.exp (-γ j * t j)

def exponentialMonomial (w t : ι → ℝ) : ℝ :=
  ∏ j, Real.exp (-w j * t j)

def productKernel (γ w t : ι → ℝ) : ℝ :=
  ∏ j, waitKernel (γ j) (w j) (t j)

theorem exponentialMonomial_eq_exp (w t : ι → ℝ) :
    exponentialMonomial w t = Real.exp (-(∑ j, w j * t j)) := by
  unfold exponentialMonomial
  rw [← Real.exp_sum]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem density_mul_monomial (γ w t : ι → ℝ) :
    priorDensity γ t * exponentialMonomial w t = productKernel γ w t := by
  unfold priorDensity exponentialMonomial productKernel waitKernel
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_assoc, ← Real.exp_add]
  have he : -γ j * t j + -w j * t j = -(γ j + w j) * t j := by ring
  rw [he]

/-- Multiplying site likelihoods before integrating adds exponent vectors. -/
theorem exponentialMonomial_mul (v w t : ι → ℝ) :
    exponentialMonomial v t * exponentialMonomial w t =
      exponentialMonomial (fun j => v j + w j) t := by
  unfold exponentialMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

theorem productKernel_integrable (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    Integrable (productKernel γ w) (positiveOrthant (ι := ι)) := by
  exact Integrable.fintype_prod (fun j => waitKernel_integrable (γ j) (w j) (hγ j) (hw j))

/-- Independent positive waiting times factor the multivariate integral. -/
theorem productKernel_integral (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    (∫ t, productKernel γ w t ∂(positiveOrthant (ι := ι))) =
      ∏ j, γ j / (γ j + w j) := by
  unfold productKernel positiveOrthant
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact waitKernel_integral (γ j) (w j) (hγ j) (hw j)

theorem priorDensity_integral (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t ∂(positiveOrthant (ι := ι))) = 1 := by
  have h := productKernel_integral γ (fun _ => 0) hγ (fun _ => le_rfl)
  have he : productKernel γ (fun _ => 0) = priorDensity γ := by
    funext t
    simp only [productKernel, waitKernel, priorDensity, add_zero]
  rw [he] at h
  calc
    _ = ∏ j, γ j / (γ j + 0) := h
    _ = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp only [add_zero, div_self (hγ j).ne']

/-- Every finite signed exponential expansion can be integrated exactly.
Coefficients may be negative; absolute integrability is established first. -/
theorem finite_exponential_prior_integral {κ : Type*} [Fintype κ]
    (γ : ι → ℝ) (coefficient : κ → ℝ) (w : κ → ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ a j, 0 ≤ w a j) :
    (∫ t, priorDensity γ t * (∑ a, coefficient a * exponentialMonomial (w a) t)
      ∂(positiveOrthant (ι := ι))) =
      ∑ a, coefficient a * ∏ j, γ j / (γ j + w a j) := by
  have hpoint (t : ι → ℝ) :
      priorDensity γ t * (∑ a, coefficient a * exponentialMonomial (w a) t) =
        ∑ a, coefficient a * productKernel γ (w a) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← density_mul_monomial]
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ (fun a _ =>
    (productKernel_integrable γ (w a) hγ (hw a)).const_mul (coefficient a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul, productKernel_integral γ (w a) hγ (hw a)]

end

end PatternPruningChallenge

/- Source module: PatternPruning.Symbolic -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

structure Population where
  c : ℝ
  r : ℝ
  hc : 0 ≤ c
  hr : 0 < r

structure WaitingMask (ι : Type) where
  value : ι → ℝ
  nonneg : ∀ j, 0 ≤ value j

/-- Each edge spans a nonnegative linear combination of independent waiting
times. In a ranked species tree its mask consists of consecutive zeroes/ones. -/
inductive PriorTree (ι : Type) where
  | leaf (x : Fin 4)
  | fork (left right : PriorTree ι)
  | edge (population : Population) (mask : WaitingMask ι) (child : PriorTree ι)

variable {ι : Type} [Fintype ι]

def realize (t : ι → ℝ) : PriorTree ι → Tree
  | .leaf x => .leaf x
  | .fork l r => .fork (realize t l) (realize t r)
  | .edge p m child => .edge p.c p.r (∑ j, m.value j * t j) (realize t child)

/-- Finite signed exponential expansions; no positivity of coefficients is assumed. -/
structure ExponentialVector (ι : Type) (n : ℕ) where
  Index : Type
  indexFintype : Fintype Index
  weight : Index → ι → ℝ
  coefficient : Index → Vec n
  nonneg : ∀ a j, 0 ≤ weight a j

attribute [instance] ExponentialVector.indexFintype

def exponentialVectorValue {n : ℕ} (A : ExponentialVector ι n) (t : ι → ℝ) : Vec n :=
  ∑ a, exponentialMonomial (A.weight a) t • A.coefficient a

def leafExpansion (n : ℕ) (x : Fin 4) : ExponentialVector ι n where
  Index := Fin 4
  indexFintype := inferInstance
  weight := fun _ _ => 0
  coefficient := fun g => (walsh g x / 4) • basisCharge n g
  nonneg := fun _ _ => le_rfl

def forkExpansion {n : ℕ} (A B : ExponentialVector ι n) : ExponentialVector ι n where
  Index := A.Index × B.Index
  indexFintype := inferInstance
  weight := fun ab j => A.weight ab.1 j + B.weight ab.2 j
  coefficient := fun ab => convolve n (A.coefficient ab.1) (B.coefficient ab.2)
  nonneg := fun ab j => add_nonneg (A.nonneg ab.1 j) (B.nonneg ab.2 j)

def edgeExpansion {n : ℕ} (p : Population) (m : WaitingMask ι)
    (A : ExponentialVector ι n) : ExponentialVector ι n where
  Index := A.Index × Fin (n+1)
  indexFintype := inferInstance
  weight := fun ak j => A.weight ak.1 j + lambda p.c p.r ak.2 * m.value j
  coefficient := fun ak => A.coefficient ak.1 ᵥ* projector n p.c p.r ak.2
  nonneg := fun ak j => add_nonneg (A.nonneg ak.1 j)
    (mul_nonneg (lambda_nonneg p.c p.r p.hc p.hr.le _) (m.nonneg j))

def priorExpansion (n : ℕ) : PriorTree ι → ExponentialVector ι n
  | .leaf x => leafExpansion n x
  | .fork l r => forkExpansion (priorExpansion n l) (priorExpansion n r)
  | .edge p m child => edgeExpansion p m (priorExpansion n child)

def convolveLinearLeft (n : ℕ) (v : Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun := fun u => convolve n u v
  map_add' := fun a b => convolve_add_left n a b v
  map_smul' := fun a u => convolve_smul_left n a u v

def convolveLinearRight (n : ℕ) (u : Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun := fun v => convolve n u v
  map_add' := fun a b => convolve_add_right n u a b
  map_smul' := fun a v => convolve_smul_right n a u v

theorem convolve_sum_left {κ : Type*} [Fintype κ] (n : ℕ) (a : κ → Vec n) (v : Vec n) :
    convolve n (∑ k, a k) v = ∑ k, convolve n (a k) v := by
  exact map_sum (convolveLinearLeft n v) a Finset.univ

theorem convolve_sum_right {κ : Type*} [Fintype κ] (n : ℕ) (u : Vec n) (a : κ → Vec n) :
    convolve n u (∑ k, a k) = ∑ k, convolve n u (a k) := by
  exact map_sum (convolveLinearRight n u) a Finset.univ

theorem leafExpansion_value (n : ℕ) (x : Fin 4) (t : ι → ℝ) :
    exponentialVectorValue (leafExpansion (ι := ι) n x) t = observation n x := by
  change (∑ a : Fin 4, exponentialMonomial (fun _ : ι => 0) t •
    ((walsh a x / 4) • basisCharge n a)) = observation n x
  simp [exponentialMonomial, observation]

theorem forkExpansion_value {n : ℕ} (A B : ExponentialVector ι n) (t : ι → ℝ) :
    exponentialVectorValue (forkExpansion A B) t =
      convolve n (exponentialVectorValue A t) (exponentialVectorValue B t) := by
  change (∑ ab : A.Index × B.Index,
    exponentialMonomial (fun j => A.weight ab.1 j + B.weight ab.2 j) t •
      convolve n (A.coefficient ab.1) (B.coefficient ab.2)) = _
  rw [Fintype.sum_prod_type]
  unfold exponentialVectorValue
  rw [convolve_sum_left]
  simp_rw [convolve_sum_right, convolve_smul_left, convolve_smul_right, smul_smul,
    ← exponentialMonomial_mul]

theorem scalar_mask_monomial (a : ℝ) (m : ι → ℝ) (t : ι → ℝ) :
    exponentialMonomial (fun j => a * m j) t =
      Real.exp (-a * (∑ j, m j * t j)) := by
  rw [exponentialMonomial_eq_exp]
  congr 1
  rw [Finset.mul_sum]
  simp only [mul_assoc, neg_mul, Finset.sum_neg_distrib]

theorem edgeExpansion_value {n : ℕ} (p : Population) (m : WaitingMask ι)
    (A : ExponentialVector ι n) (t : ι → ℝ) :
    exponentialVectorValue (edgeExpansion p m A) t =
      evolve n p.c p.r (∑ j, m.value j * t j) (exponentialVectorValue A t) := by
  change (∑ ak : A.Index × Fin (n+1),
    exponentialMonomial (fun j => A.weight ak.1 j + lambda p.c p.r ak.2 * m.value j) t •
      (A.coefficient ak.1 ᵥ* projector n p.c p.r ak.2)) = _
  rw [Fintype.sum_prod_type]
  unfold exponentialVectorValue
  rw [map_sum]
  simp_rw [map_smul, actual_edge_spectral n p.c p.r p.hc p.hr,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  rw [← scalar_mask_monomial]
  rw [exponentialMonomial_mul]

/-- The actual matrix-exponential pruning recurrence is a finite exponential
polynomial in the common species waiting times. -/
theorem priorExpansion_correct (n : ℕ) (T : PriorTree ι) (t : ι → ℝ) :
    exponentialVectorValue (priorExpansion n T) t = prune n (realize t T) := by
  induction T with
  | leaf x => simpa [priorExpansion, realize, prune] using leafExpansion_value n x t
  | fork l r hl hr =>
      rw [priorExpansion, forkExpansion_value, hl, hr]
      rfl
  | edge p m child h =>
      rw [priorExpansion, edgeExpansion_value, h]
      rfl

def rootLinear (n : ℕ) (c r : ℝ) : Vec n →ₗ[ℝ] ℝ where
  toFun := rootEvaluation n c r
  map_add' := by
    intro a b
    simp [rootEvaluation, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp [rootEvaluation, mul_assoc, Finset.mul_sum]

def priorSiteProbability (n : ℕ) (root : Population) (T : PriorTree ι) (t : ι → ℝ) : ℝ :=
  rootEvaluation n root.c root.r (prune n (realize t T))

theorem prior_site_probability_expansion (n : ℕ) (root : Population) (T : PriorTree ι)
    (t : ι → ℝ) :
    priorSiteProbability n root T t =
      ∑ a : (priorExpansion n T).Index,
        rootEvaluation n root.c root.r ((priorExpansion n T).coefficient a) *
          exponentialMonomial ((priorExpansion n T).weight a) t := by
  unfold priorSiteProbability
  rw [← priorExpansion_correct n T t]
  change rootLinear n root.c root.r
    (∑ a, exponentialMonomial ((priorExpansion n T).weight a) t •
      (priorExpansion n T).coefficient a) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- Exact prior integration is proved for the actual tree pruning definition,
not for an assumed likelihood oracle. This includes the published Yule prior. -/
theorem actual_prior_integral (n : ℕ) (root : Population) (T : PriorTree ι)
    (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t * priorSiteProbability n root T t
      ∂(positiveOrthant (ι := ι))) =
      ∑ a : (priorExpansion n T).Index,
        rootEvaluation n root.c root.r ((priorExpansion n T).coefficient a) *
          ∏ j, γ j / (γ j + (priorExpansion n T).weight a j) := by
  simp_rw [prior_site_probability_expansion]
  exact finite_exponential_prior_integral γ
    (fun a => rootEvaluation n root.c root.r ((priorExpansion n T).coefficient a))
    (priorExpansion n T).weight hγ (priorExpansion n T).nonneg

/-- A finite collection of sites can share the same species waiting times. -/
theorem exponentialMonomial_finite_product {κ : Type*} [Fintype κ]
    (w : κ → ι → ℝ) (t : ι → ℝ) :
    (∏ a, exponentialMonomial (w a) t) =
      exponentialMonomial (fun j => ∑ a, w a j) t := by
  simp only [exponentialMonomial_eq_exp]
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actual_alignment_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (root : Population) (T : κ → PriorTree ι) (t : ι → ℝ) :
    (∏ site, priorSiteProbability n root (T site) t) =
      ∑ choice : (∀ site, (priorExpansion n (T site)).Index),
        (∏ site, rootEvaluation n root.c root.r
          ((priorExpansion n (T site)).coefficient (choice site))) *
        exponentialMonomial (fun j => ∑ site,
          (priorExpansion n (T site)).weight (choice site) j) t := by
  simp_rw [prior_site_probability_expansion]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro choice _
  rw [Finset.prod_mul_distrib, exponentialMonomial_finite_product]

/-- Exact shared-age evidence: conditional site probabilities are multiplied
before the common waiting times are integrated out. -/
theorem actual_alignment_prior_integral {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (root : Population) (T : κ → PriorTree ι)
    (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t * (∏ site, priorSiteProbability n root (T site) t)
      ∂(positiveOrthant (ι := ι))) =
      ∑ choice : (∀ site, (priorExpansion n (T site)).Index),
        (∏ site, rootEvaluation n root.c root.r
          ((priorExpansion n (T site)).coefficient (choice site))) *
        ∏ j, γ j / (γ j + ∑ site,
          (priorExpansion n (T site)).weight (choice site) j) := by
  simp_rw [actual_alignment_expansion]
  apply finite_exponential_prior_integral γ _ _ hγ
  intro choice j
  exact Finset.sum_nonneg (fun site _ => (priorExpansion n (T site)).nonneg (choice site) j)

end

end PatternPruningChallenge
