import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Matrix

noncomputable section

namespace NonreversibleLogdet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A finite transition kernel transporting an older state law ρ to a younger
state law π. Neither detailed balance nor stationarity is required. -/
structure MarkovTransport (ρ π : n → ℝ) (K : Matrix n n ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row_sum : ∀ i, ∑ j, K i j = 1
  transport : ∀ j, ∑ i, ρ i * K i j = π j

/-- Stationarity is the special case of an unchanged state law. -/
abbrev StationaryKernel (π : n → ℝ) (K : Matrix n n ℝ) : Prop := MarkovTransport π π K

/-- The weighted second moment of a real contrast. -/
def energy (π f : n → ℝ) : ℝ := ∑ i, π i * (f i)^2

/-- Pairwise pattern matrix when the two descendants have the same transition P. -/
def gram (π : n → ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Pᵀ * Matrix.diagonal π * P

lemma row_variance (K : Matrix n n ℝ) (f : n → ℝ) (i : n)
    (hrow : ∑ j, K i j = 1) :
    ∑ j, K i j * (f j - (K *ᵥ f) i)^2 =
      (∑ j, K i j * (f j)^2) - ((K *ᵥ f) i)^2 := by
  have hmean : ∑ j, K i j * f j = (K *ᵥ f) i := rfl
  calc
    _ = (∑ j, K i j * (f j)^2) -
        2 * (K *ᵥ f) i * (∑ j, K i j * f j) +
        ((K *ᵥ f) i)^2 * (∑ j, K i j) := by
      calc
        _ = ∑ j, (K i j * (f j)^2 -
            (2 * (K *ᵥ f) i) * (K i j * f j) + ((K *ᵥ f) i)^2 * K i j) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hrow, hmean]; ring

/-- Exact transported variance decomposition; no reversibility or stationarity. -/
theorem energy_gap (ρ π : n → ℝ) (K : Matrix n n ℝ)
    (hK : MarkovTransport ρ π K) (f : n → ℝ) :
    energy π f - energy ρ (K *ᵥ f) =
      ∑ i, ρ i * ∑ j, K i j * (f j - (K *ᵥ f) i)^2 := by
  have hfirst : (∑ i, ρ i * ∑ j, K i j * (f j)^2) = energy π f := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    unfold energy
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hK.transport]
  simp_rw [row_variance K f _ (hK.row_sum _), mul_sub]
  rw [Finset.sum_sub_distrib, hfirst]
  rfl

/-- Transported finite Markov kernels contract the corresponding weighted second moments. -/
theorem energy_contracts (ρ π : n → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (K : Matrix n n ℝ) (hK : MarkovTransport ρ π K) (f : n → ℝ) :
    energy ρ (K *ᵥ f) ≤ energy π f := by
  have h : 0 ≤ energy π f - energy ρ (K *ᵥ f) := by
    rw [energy_gap ρ π K hK f]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hρ i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hK.nonneg i j) (sq_nonneg _))
  linarith

lemma gram_quadratic (π : n → ℝ) (P : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (gram π P *ᵥ x) = energy π (P *ᵥ x) := by
  unfold gram
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal, energy]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma gram_hermitian (π : n → ℝ) (P : Matrix n n ℝ) :
    (gram π P).IsHermitian := by
  simpa [gram] using Matrix.isHermitian_conjTranspose_mul_mul P
    (Matrix.isHermitian_diagonal π)

/-- The difference of recent and older pair kernels is positive semidefinite. -/
theorem gram_contracts (ρ π : n → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (K P : Matrix n n ℝ) (hK : MarkovTransport ρ π K) :
    (gram π P - gram ρ (K * P)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((gram_hermitian π P).sub (gram_hermitian ρ (K * P))) ?_
  intro x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, gram_quadratic,
    ← Matrix.mulVec_mulVec]
  exact sub_nonneg.mpr (energy_contracts ρ π hρ K hK (P *ᵥ x))

/-- A contrast taking at least two distinct values. -/
def Nonconstant (f : n → ℝ) : Prop := ∃ i j, f i ≠ f j

/-- A strictly positive transport kernel strictly contracts every nonconstant contrast. -/
theorem energy_strictly_contracts (ρ π : n → ℝ) (hρ : ∀ i, 0 < ρ i)
    (K : Matrix n n ℝ) (hK : MarkovTransport ρ π K)
    (hpos : ∀ i j, 0 < K i j) (f : n → ℝ) (hf : Nonconstant f) :
    energy ρ (K *ᵥ f) < energy π f := by
  obtain ⟨a, b, hab⟩ := hf
  have hex : ∃ j, f j ≠ (K *ᵥ f) a := by
    by_cases ha : f a = (K *ᵥ f) a
    · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨j, hj⟩ := hex
  have hinner : 0 < ∑ k, K a k * (f k - (K *ᵥ f) a)^2 := by
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hK.nonneg a k) (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hpos a j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩
  have htotal : 0 < ∑ i, ρ i * ∑ k, K i k * (f k - (K *ᵥ f) i)^2 := by
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hρ i).le
      (Finset.sum_nonneg fun k _ => mul_nonneg (hK.nonneg i k) (sq_nonneg _)))
      ⟨a, Finset.mem_univ a, mul_pos (hρ a) hinner⟩
  rw [← energy_gap ρ π K hK f] at htotal
  linarith

/-- Invertible stochastic transitions preserve nonconstancy. -/
theorem nonconstant_mulVec (P : Matrix n n ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (hinj : Function.Injective P.mulVec)
    (x : n → ℝ) (hx : Nonconstant x) : Nonconstant (P *ᵥ x) := by
  obtain ⟨a, b, hab⟩ := hx
  by_contra hn
  have hc : ∀ i, (P *ᵥ x) i = (P *ᵥ x) a := by
    intro i
    by_contra hi
    exact hn ⟨i, a, hi⟩
  have hm : P *ᵥ x = P *ᵥ (fun _ => (P *ᵥ x) a) := by
    funext i
    rw [hc i]
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow i]
  have heq := hinj hm
  exact hab ((congrFun heq a).trans (congrFun heq b).symm)

/-- No reversibility is needed for strict loss of a nonconstant contrast. -/
theorem gram_strict_contrast (ρ π : n → ℝ) (hρ : ∀ i, 0 < ρ i)
    (K P : Matrix n n ℝ) (hK : MarkovTransport ρ π K)
    (hpos : ∀ i j, 0 < K i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hinj : Function.Injective P.mulVec)
    (x : n → ℝ) (hx : Nonconstant x) :
    0 < x ⬝ᵥ ((gram π P - gram ρ (K * P)) *ᵥ x) := by
  simp only [Matrix.sub_mulVec, dotProduct_sub, gram_quadratic, ← Matrix.mulVec_mulVec]
  exact sub_pos.mpr (energy_strictly_contracts ρ π hρ K hK hpos (P *ᵥ x)
    (nonconstant_mulVec P hrow hinj x hx))

/-- The pair matrix is positive definite when all state weights are positive
and the transition is injective. -/
theorem gram_posDef (π : n → ℝ) (hπ : ∀ i, 0 < π i)
    (P : Matrix n n ℝ) (hinj : Function.Injective P.mulVec) :
    (gram π P).PosDef := by
  have hD : (Matrix.diagonal π).PosDef := Matrix.PosDef.diagonal hπ
  simpa [gram] using hD.conjTranspose_mul_mul_same hinj

end NonreversibleLogdet
