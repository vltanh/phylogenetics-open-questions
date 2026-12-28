import PatternPruning.Bridge
import PatternPruning.Laplace

set_option autoImplicit false

namespace PatternPruning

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

end PatternPruning
