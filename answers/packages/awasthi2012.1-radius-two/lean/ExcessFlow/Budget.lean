module
public import ExcessFlow.Metric
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

theorem binary_step (left right pa pb a b x y : ℝ)
    (h : left + 2*pa ≤ 2*a) (k : right + 2*pb ≤ 2*b) :
    left + right + (pa+x+pb+y) + 2*((pa+x+pb+y)/2) ≤ 2*(a+b+x+y) := by
  linarith only [h,k]

theorem witness_price (d c q h v K : ℝ) (matching : c ≤ 2*q)
    (lengths : h + v ≤ d + q) (crossing : d-c ≤ h)
    (feasible : K ≤ h - (d-c) + 2*v) : K ≤ 6*q := by
  linarith only [matching,lengths,crossing,feasible]

theorem contract {E : Type} [Fintype E] (v : ℝ) (z : E → ℝ) (r : Finset E)
    (p : 0 ≤ v) (nn : ∀ e, 0 ≤ z e) (big : ∀ e ∈ r, 1/4 ≤ z e) :
    (r.card : ℝ) ≤ 4*(v + ∑ e, z e) ∧
      v + ∑ e ∈ r, (1 + z e) ≤ 5*(v + ∑ e, z e) := by
  have a := sum_le_sum (s := r) (fun e he => big e he)
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ r) (fun e _ _ => nn e)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_const,nsmul_eq_mul] at a
  constructor <;> linarith only [p,a,b]

theorem level {J : Type} [Fintype J] (i : ℕ) (delta mass mixedCost : J → ℝ)
    (fine : ℝ) (nonneg : ∀ j, 0 ≤ mixedCost j)
    (short : ∀ j, delta j ≤ 8*(2:ℝ)^i)
    (pack : ∀ j, mixedCost j ≤ 2*mass j)
    (both : ∑ j, mass j ≤ 2*fine) :
    ∑ j, delta j * mixedCost j ≤ 32*((2:ℝ)^i * fine) := by
  have a : ∑ j, delta j * mixedCost j ≤ ∑ j, (16*(2:ℝ)^i)*mass j := by
    apply sum_le_sum
    intro j _
    have u := mul_le_mul_of_nonneg_right (short j) (nonneg j)
    have v := mul_le_mul_of_nonneg_left (pack j) (show 0 ≤ 8*(2:ℝ)^i by positivity)
    linarith only [u,v]
  rw [← mul_sum] at a
  linarith only [a,mul_le_mul_of_nonneg_left both (show 0 ≤ 16*(2:ℝ)^i by positivity)]

theorem total {A : Type} [Fintype A] (m n : ℕ) (w : A → ℝ) (d : A → ℕ)
    (near far : A → ℕ → ℕ) (bands : ℕ → Finset ℕ) (raw fine price : ℕ → ℝ)
    (pos : ∀ a, 0 ≤ w a) (sorted : ∀ a, Monotone (near a))
    (gap : ∀ a, ∀ i < m, far a i ≤ near a i + d a)
    (dis : (↑(range n) : Set ℕ).PairwiseDisjoint bands)
    (sizes : ∀ i < n, (bands i).card = 2^i)
    (good : ∀ i < n, ∃ r ∈ bands i,
      raw i ≤ ∑ a, w a * score m r (near a) (far a) ∧
      ∀ j ∈ bands i, ∑ a, w a * score m r (near a) (far a) ≤
        ∑ a, w a * score m j (near a) (far a))
    (base : fine n = 0) (nn : 0 ≤ fine 0) (step : ∀ i < n, fine i ≤ raw i + fine (i+1))
    (stitch : ∀ i < n, price i ≤ 32*((2:ℝ)^i * fine i)) :
    ∑ i ∈ range n, price i ≤ 64 * harmonic m * ∑ a, w a * (d a : ℝ) := by
  have b := radius_total m ((range n).biUnion bands) w d near far pos sorted gap
  have a := (dyadic n bands (fun r => ∑ j, w j * score m r (near j) (far j))
    raw dis sizes good).trans b
  have t := sum_le_sum (s := range n) (fun i hi => stitch i (mem_range.mp hi))
  rw [← mul_sum] at t
  linarith only [t,refinement n fine raw base step,nn,a]

theorem radius_two (edges vertices optimum chosen : ℕ)
    (graph : vertices ≤ edges + 1) (positive : 1 ≤ optimum) (tree : vertices = edges+1 → chosen ≤ optimum)
    (pairing : chosen ≤ 2*optimum) :
    edges + chosen + vertices ≤ 2*(edges + optimum) := by
  by_cases h : vertices = edges+1
  · have g := tree h
    omega
  omega

end ExcessFlow
