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
  sorry

@[simp] theorem counts_ofCounts (n : ℕ) (s : Counts) (h : degree s ≤ n) :
    counts (ofCounts n s h) = s := by
  sorry

theorem grade_le {n : ℕ} (s : State n) : grade s ≤ n := by
  sorry

theorem state_card_le (n : ℕ) : Fintype.card (State n) ≤ (n+1)^3 := by
  sorry

theorem degree_plus (s t : Counts) :
    degree (plusCounts s t) = degree s + degree t := by
  sorry

/-- Each merger with nonzero multiplicity removes one or two nonzero charges. -/
theorem move_lowers (s : Counts) (a : Fin 6)
    (h : 0 < (rawMoves s a).1) : degree (rawMoves s a).2 < degree s := by
  sorry

/-- The six merger multiplicities account for every unordered pair. -/
theorem sum_move_weights (s : Counts) :
    (∑ a : Fin 6, ((rawMoves s a).1 : ℝ)) = ((degree s).choose 2 : ℝ) := by
  sorry

theorem lambda_succ (c r : ℝ) (k : ℕ) :
    lambda c r (k+1) = lambda c r k + c*k + r := by
  sorry

theorem lambda_strictMono (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    StrictMono (lambda c r) := by
  sorry

theorem generator_diagonal (n : ℕ) (c r : ℝ) (s : State n) :
    generator n c r s s = -lambda c r (grade s) := by
  sorry

theorem generator_upper_zero (n : ℕ) (c r : ℝ) (s t : State n)
    (hne : s ≠ t) (hle : grade s ≤ grade t) : generator n c r s t = 0 := by
  sorry

theorem generator_offdiag_nonneg (n : ℕ) (c r : ℝ) (hc : 0 ≤ c)
    (s t : State n) (hne : s ≠ t) : 0 ≤ generator n c r s t := by
  sorry

theorem sum_generator_row (n : ℕ) (c r : ℝ) (s : State n) :
    (∑ t : State n, generator n c r s t) = -r * grade s := by
  sorry

end PatternPruningChallenge

/- Source module: PatternPruning.Filtration -/
set_option autoImplicit false

namespace PatternPruningChallenge

open scoped Matrix

noncomputable def degreeProduct (λ : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X + Polynomial.C (λ 0)
  | k+1 => (Polynomial.X + Polynomial.C (λ (k+1))) * degreeProduct λ k

theorem degreeProduct_eq_range (λ : ℕ → ℝ) (n : ℕ) :
    degreeProduct λ n = ∏ k ∈ Finset.range (n+1),
      (Polynomial.X + Polynomial.C (λ k)) := by
  sorry

theorem degreeProduct_eq_fin (λ : ℕ → ℝ) (n : ℕ) :
    degreeProduct λ n = ∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C (λ k)) := by
  sorry

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Killing the top diagonal grade lowers the support by one entire level. -/
theorem shifted_support_lowers (Q : Matrix ι ι ℝ) (d : ι → ℕ) (λ : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -λ (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (k : ℕ) (v : ι → ℝ) (hv : ∀ i, k < d i → v i = 0) :
    ∀ i, k ≤ d i → (v ᵥ* (Q + λ k • (1 : Matrix ι ι ℝ))) i = 0 := by
  sorry

/-- Degree n+1, rather than the cubic state-space dimension, suffices. -/
theorem vecMul_degreeProduct_zero (Q : Matrix ι ι ℝ) (d : ι → ℕ) (λ : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -λ (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (v : ι → ℝ) (hv : ∀ i, n < d i → v i = 0) :
    v ᵥ* Polynomial.aeval Q (degreeProduct λ n) = 0 := by
  sorry

theorem graded_annihilator (Q : Matrix ι ι ℝ) (d : ι → ℕ) (λ : ℕ → ℝ)
    (hdiag : ∀ i, Q i i = -λ (d i))
    (hupper : ∀ i j, i ≠ j → d i ≤ d j → Q i j = 0)
    (n : ℕ) (hd : ∀ i, d i ≤ n) :
    Polynomial.aeval Q (∏ k : Fin (n+1),
      (Polynomial.X + Polynomial.C (λ k))) = 0 := by
  sorry

end General

/-- The actual six-transition JC charged-coalescent generator satisfies the
small annihilating polynomial used by the exact edge algorithm. -/
theorem generator_annihilator (n : ℕ) (c r : ℝ) :
    Polynomial.aeval (generator n c r)
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C (lambda c r k))) = 0 := by
  sorry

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
  sorry

section Algebra

variable {A ι : Type*} [Ring A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem sum_lagrange_evaluations (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v) :
    (∑ i, Polynomial.aeval Q (Lagrange.basis Finset.univ v i)) = 1 := by
  sorry

/-- The evaluated Lagrange factors are right eigenvectors for multiplication
by Q. No choice of eigenbasis or diagonalization is assumed. -/
theorem lagrange_evaluation_eigen (Q : A) (v : ι → ℝ)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (i : ι) :
    Q * Polynomial.aeval Q (Lagrange.basis Finset.univ v i) =
      v i • Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  sorry

end Algebra

section Exponential

variable {A ι : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℚ A] [CompleteSpace A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Exponentiation preserves the scalar intertwining relation. -/
theorem exp_mul_of_eigen (Q P : A) (x t : ℝ) (hQP : Q * P = x • P) :
    NormedSpace.exp (t • Q) * P = Real.exp (t * x) • P := by
  sorry

/-- A square-free annihilating polynomial yields an exact finite exponential
formula. This proves equality to the actual analytic exponential. -/
theorem exp_eq_lagrange_sum (Q : A) (v : ι → ℝ)
    (hv : Function.Injective v)
    (hzero : Polynomial.aeval Q (Lagrange.nodal Finset.univ v) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (t * v i) •
        Polynomial.aeval Q (Lagrange.basis Finset.univ v i) := by
  sorry

end Exponential

/-- The degree-n polynomial used to propagate a population edge. -/
def spectralPolynomial (n : ℕ) (λ : Fin (n+1) → ℝ) (t : ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (Real.exp (-λ i * t)) *
    Lagrange.basis Finset.univ (fun j => -λ j) i

theorem spectralPolynomial_natDegree_le (n : ℕ) (λ : Fin (n+1) → ℝ)
    (hλ : Function.Injective λ) (t : ℝ) :
    (spectralPolynomial n λ t).natDegree ≤ n := by
  sorry

open scoped Matrix.Norms.Operator in
theorem matrix_exp_eq_lagrange_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) (λ : Fin (n+1) → ℝ)
    (hλ : Function.Injective λ)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C (λ k))) = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) =
      ∑ i, Real.exp (-λ i * t) • Polynomial.aeval Q
        (Lagrange.basis Finset.univ (fun j => -λ j) i) := by
  sorry

/-- The exact edge operator is polynomial evaluation, with n+1 scalar
exponentials. Sparse Horner application need not form a dense matrix. -/
theorem spectralPolynomial_evaluates_to_exp {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) (λ : Fin (n+1) → ℝ)
    (hλ : Function.Injective λ)
    (hzero : Polynomial.aeval Q
      (∏ k : Fin (n+1), (Polynomial.X + Polynomial.C (λ k))) = 0) (t : ℝ) :
    Polynomial.aeval Q (spectralPolynomial n λ t) = NormedSpace.exp (t • Q) := by
  sorry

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
  sorry

theorem convolve_add_right (n : ℕ) (u v w : Vec n) :
    convolve n u (v+w) = convolve n u v + convolve n u w := by
  sorry

theorem convolve_smul_left (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n (a • u) v = a • convolve n u v := by
  sorry

theorem convolve_smul_right (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n u (a • v) = a • convolve n u v := by
  sorry

@[simp] theorem convolve_zero_left (n : ℕ) (v : Vec n) : convolve n 0 v = 0 := by
  sorry

@[simp] theorem convolve_zero_right (n : ℕ) (v : Vec n) : convolve n v 0 = 0 := by
  sorry

@[simp] theorem sumTerms_nil (n : ℕ) : sumTerms n [] = 0 := by
  sorry

@[simp] theorem sumTerms_cons (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (a :: l) = a.1 • a.2 + sumTerms n l := by
  sorry

theorem sumTerms_append (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l ++ r) = sumTerms n l + sumTerms n r := by
  sorry

theorem sumTerms_edge (n : ℕ) (L : Vec n →ₗ[ℝ] Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun a => (a.1, L a.2)) = L (sumTerms n l) := by
  sorry

theorem sumTerms_fixed_fork (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (a.1 • a.2) (sumTerms n l) := by
  sorry

theorem sumTerms_fork (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l.flatMap fun a => r.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (sumTerms n l) (sumTerms n r) := by
  sorry

/-- Pruning computes the entire inverse-Fourier sum without expanding its
exponentially many leaf-charge assignments. -/
theorem prune_eq_expansion (n : ℕ) (T : Tree) :
    prune n T = sumTerms n (expansion n T) := by
  sorry

theorem rootEvaluation_sumTerms (n : ℕ) (c r : ℝ) (l : List (ℝ × Vec n)) :
    rootEvaluation n c r (sumTerms n l) =
      (l.map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  sorry

theorem site_probability_eq_expansion (n : ℕ) (c r : ℝ) (T : Tree) :
    rootEvaluation n c r (prune n T) =
      ((expansion n T).map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  sorry

theorem flatMap_map_length {α β γ : Type*} (l : List α) (r : List β) (f : α → β → γ) :
    (l.flatMap fun a => r.map (f a)).length = l.length*r.length := by
  sorry

theorem expansion_length (n : ℕ) (T : Tree) :
    (expansion n T).length = 4^(leafCount T) := by
  sorry

end PatternPruningChallenge

/- Source module: PatternPruning.Bridge -/
set_option autoImplicit false

namespace PatternPruningChallenge

noncomputable section

open scoped BigOperators Matrix

theorem lambda_nonneg (c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ lambda c r k := by
  sorry

theorem lambda_pos (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    0 < lambda c r k := by
  sorry

theorem finite_lambda_injective (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r) :
    Function.Injective (fun k : Fin (n+1) => lambda c r k) := by
  sorry

/-- This applies the spectral interpolation theorem to the actual six-move
charged-coalescent generator; an annihilator is not a hypothesis. -/
theorem actual_generator_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) :
    Polynomial.aeval (generator n c r)
      (spectralPolynomial n (fun k => lambda c r k) t) =
      NormedSpace.exp (t • generator n c r) := by
  sorry

noncomputable def projector (n : ℕ) (c r : ℝ) (k : Fin (n+1)) :
    Matrix (State n) (State n) ℝ :=
  Polynomial.aeval (generator n c r)
    (Lagrange.basis Finset.univ (fun j : Fin (n+1) => -lambda c r j) k)

theorem actual_edge_spectral (n : ℕ) (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (t : ℝ) (v : Vec n) :
    evolve n c r t v =
      ∑ k : Fin (n+1), Real.exp (-lambda c r k * t) •
        (v ᵥ* projector n c r k) := by
  sorry

/-- Fuel equal to the count bound is sufficient: every positive transition
strictly lowers the number of nonzero charges. -/
theorem rootMoment_succ_stable (c r : ℝ) (fuel : ℕ) (s : Counts)
    (hs : degree s ≤ fuel) :
    rootMoment c r fuel s = rootMoment c r (fuel+1) s := by
  sorry

theorem rootMoment_recurrence (c r : ℝ) (n : ℕ) (s : Counts)
    (hs : degree s ≤ n) (hpos : 0 < degree s) :
    rootMoment c r n s =
      (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
        rootMoment c r n (rawMoves s a).2) / lambda c r (degree s) := by
  sorry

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
  sorry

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
  sorry

theorem generator_power_preserves_support (n : ℕ) (c r : ℝ) (k m : ℕ)
    (v : Vec n) (hv : degreeSupported k v) :
    degreeSupported k (v ᵥ* (generator n c r)^m) := by
  sorry

theorem generator_polynomial_preserves_support (n : ℕ) (c r : ℝ) (k : ℕ)
    (v : Vec n) (hv : degreeSupported k v) (p : Polynomial ℝ) :
    degreeSupported k (v ᵥ* Polynomial.aeval (generator n c r) p) := by
  sorry

theorem evolve_preserves_support (n : ℕ) (c r t : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (k : ℕ) (v : Vec n)
    (hv : degreeSupported k v) : degreeSupported k (evolve n c r t v) := by
  sorry

theorem charge_degree_le_one (g : Fin 4) : degree (chargeCounts g) ≤ 1 := by
  sorry

theorem observation_support (n : ℕ) (x : Fin 4) :
    degreeSupported 1 (observation n x) := by
  sorry

theorem convolve_support (n a b : ℕ) (u v : Vec n)
    (hu : degreeSupported a u) (hv : degreeSupported b v) :
    degreeSupported (a+b) (convolve n u v) := by
  sorry

def TreePositiveRates : Tree → Prop
  | .leaf _ => True
  | .fork l r => TreePositiveRates l ∧ TreePositiveRates r
  | .edge c r _ child => 0 ≤ c ∧ 0 < r ∧ TreePositiveRates child

/-- The actual pruned vector never has degree exceeding its subtree's
number of observed leaves, even in a larger enclosing state space. -/
theorem prune_support (n : ℕ) (T : Tree) (hT : TreePositiveRates T) :
    degreeSupported (leafCount T) (prune n T) := by
  sorry

/-- No nonzero convolution term is lost when the enclosing capacity is at
least the sum of the two subtree capacities. -/
theorem convolution_has_no_truncation (n a b : ℕ) (hab : a+b ≤ n)
    (u v : Vec n) (hu : degreeSupported a u) (hv : degreeSupported b v)
    (s t : State n) (hus : u s ≠ 0) (hvt : v t ≠ 0) :
    ∃ z : State n, counts z = plusCounts (counts s) (counts t) := by
  sorry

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
  sorry

theorem vertices_identity (T : CostShape) : vertices T + 1 = 2 * leaves T := by
  sorry

theorem sixth_power_cross (a b : ℕ) :
    a ^ 6 + b ^ 6 + 20 * (a ^ 3 * b ^ 3) ≤ (a + b) ^ 6 := by
  sorry

/-- The expensive convolutions telescope across the tree. -/
theorem forkWork_bound (T : CostShape) :
    20 * forkWork T + leaves T ≤ leaves T ^ 6 := by
  sorry

theorem fourthWork_bound_aux (T : CostShape) (N : ℕ) (hN : leaves T ≤ N) :
    fourthWork T ≤ vertices T * N ^ 4 := by
  sorry

theorem fourthWork_bound (T : CostShape) : fourthWork T ≤ 2 * leaves T ^ 6 := by
  sorry

/-- Constants for individual arithmetic updates are independent of n. -/
theorem normalized_work_bound (T : CostShape) :
    forkWork T + fourthWork T ≤ 3 * leaves T ^ 6 := by
  sorry

end CostShape

theorem cubic_vector_bound (n : ℕ) (hn : 0 < n) : (n+1)^3 ≤ 8*n^3 := by
  sorry

theorem sum_cubes_le_cube_sum (sizes : List ℕ) :
    (sizes.map (fun n => n^3)).sum ≤ sizes.sum^3 := by
  sorry

/-- Completed siblings retained during depth-first evaluation have disjoint
leaf sets. Their cubic capacities sum to at most the total cubic capacity. -/
theorem retained_subtree_capacity (sizes : List ℕ) (n : ℕ) (h : sizes.sum ≤ n) :
    (sizes.map (fun m => m^3)).sum ≤ n^3 := by
  sorry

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
  sorry

/-- The exact Laplace transform, proved as an actual improper integral. -/
theorem waitKernel_integral (γ w : ℝ) (hγ : 0 < γ) (hw : 0 ≤ w) :
    (∫ t : ℝ in Set.Ioi 0, waitKernel γ w t) = γ / (γ + w) := by
  sorry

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
  sorry

theorem density_mul_monomial (γ w t : ι → ℝ) :
    priorDensity γ t * exponentialMonomial w t = productKernel γ w t := by
  sorry

/-- Multiplying site likelihoods before integrating adds exponent vectors. -/
theorem exponentialMonomial_mul (v w t : ι → ℝ) :
    exponentialMonomial v t * exponentialMonomial w t =
      exponentialMonomial (fun j => v j + w j) t := by
  sorry

theorem productKernel_integrable (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    Integrable (productKernel γ w) (positiveOrthant (ι := by
  sorry

/-- Independent positive waiting times factor the multivariate integral. -/
theorem productKernel_integral (γ w : ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ j, 0 ≤ w j) :
    (∫ t, productKernel γ w t ∂(positiveOrthant (ι := by
  sorry

theorem priorDensity_integral (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t ∂(positiveOrthant (ι := by
  sorry

/-- Every finite signed exponential expansion can be integrated exactly.
Coefficients may be negative; absolute integrability is established first. -/
theorem finite_exponential_prior_integral {κ : Type*} [Fintype κ]
    (γ : ι → ℝ) (coefficient : κ → ℝ) (w : κ → ι → ℝ)
    (hγ : ∀ j, 0 < γ j) (hw : ∀ a j, 0 ≤ w a j) :
    (∫ t, priorDensity γ t * (∑ a, coefficient a * exponentialMonomial (w a) t)
      ∂(positiveOrthant (ι := by
  sorry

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
  sorry

theorem convolve_sum_right {κ : Type*} [Fintype κ] (n : ℕ) (u : Vec n) (a : κ → Vec n) :
    convolve n u (∑ k, a k) = ∑ k, convolve n u (a k) := by
  sorry

theorem leafExpansion_value (n : ℕ) (x : Fin 4) (t : ι → ℝ) :
    exponentialVectorValue (leafExpansion (ι := by
  sorry

theorem forkExpansion_value {n : ℕ} (A B : ExponentialVector ι n) (t : ι → ℝ) :
    exponentialVectorValue (forkExpansion A B) t =
      convolve n (exponentialVectorValue A t) (exponentialVectorValue B t) := by
  sorry

theorem scalar_mask_monomial (a : ℝ) (m : ι → ℝ) (t : ι → ℝ) :
    exponentialMonomial (fun j => a * m j) t =
      Real.exp (-a * (∑ j, m j * t j)) := by
  sorry

theorem edgeExpansion_value {n : ℕ} (p : Population) (m : WaitingMask ι)
    (A : ExponentialVector ι n) (t : ι → ℝ) :
    exponentialVectorValue (edgeExpansion p m A) t =
      evolve n p.c p.r (∑ j, m.value j * t j) (exponentialVectorValue A t) := by
  sorry

/-- The actual matrix-exponential pruning recurrence is a finite exponential
polynomial in the common species waiting times. -/
theorem priorExpansion_correct (n : ℕ) (T : PriorTree ι) (t : ι → ℝ) :
    exponentialVectorValue (priorExpansion n T) t = prune n (realize t T) := by
  sorry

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
  sorry

/-- Exact prior integration is proved for the actual tree pruning definition,
not for an assumed likelihood oracle. This includes the published Yule prior. -/
theorem actual_prior_integral (n : ℕ) (root : Population) (T : PriorTree ι)
    (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t * priorSiteProbability n root T t
      ∂(positiveOrthant (ι := by
  sorry

/-- A finite collection of sites can share the same species waiting times. -/
theorem exponentialMonomial_finite_product {κ : Type*} [Fintype κ]
    (w : κ → ι → ℝ) (t : ι → ℝ) :
    (∏ a, exponentialMonomial (w a) t) =
      exponentialMonomial (fun j => ∑ a, w a j) t := by
  sorry

theorem actual_alignment_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (root : Population) (T : κ → PriorTree ι) (t : ι → ℝ) :
    (∏ site, priorSiteProbability n root (T site) t) =
      ∑ choice : (∀ site, (priorExpansion n (T site)).Index),
        (∏ site, rootEvaluation n root.c root.r
          ((priorExpansion n (T site)).coefficient (choice site))) *
        exponentialMonomial (fun j => ∑ site,
          (priorExpansion n (T site)).weight (choice site) j) t := by
  sorry

/-- Exact shared-age evidence: conditional site probabilities are multiplied
before the common waiting times are integrated out. -/
theorem actual_alignment_prior_integral {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (root : Population) (T : κ → PriorTree ι)
    (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j) :
    (∫ t, priorDensity γ t * (∏ site, priorSiteProbability n root (T site) t)
      ∂(positiveOrthant (ι := by
  sorry

end

end PatternPruningChallenge
