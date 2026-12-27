module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Collision moments for the atomic part of an iid coordinate law. -/
@[expose] public section
namespace LengthPriors
open Finset

variable {ι : Type*}

/-- Each extra factor after the first two is at most the square root of the collision mass. -/
theorem atomMoment_le_sqrt_pow (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (k : ℕ) (hk : 2 ≤ k) : ∑ i ∈ s, p i ^ k ≤ (Real.sqrt (∑ i ∈ s, p i ^ 2)) ^ k := by
  let c := ∑ i ∈ s, p i^2
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => sq_nonneg (p i)
  have term (i : ι) (hi : i ∈ s) : p i ≤ Real.sqrt c :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg (p j)) hi)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  change ∑ i ∈ s, p i^(2+r) ≤ (Real.sqrt c)^(2+r)
  calc
    _ ≤ ∑ i ∈ s, p i^2 * (Real.sqrt c)^r := Finset.sum_le_sum fun i hi => by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp i hi) (term i hi) _) (sq_nonneg _)
    _ = (Real.sqrt c)^(2+r) := by rw [← Finset.sum_mul,pow_add,Real.sq_sqrt hc]

/-- Division-free form, including odd cycle lengths and zero collision mass. -/
theorem atomMoment_sq_le (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (k : ℕ) (hk : 2 ≤ k) : (∑ i ∈ s, p i ^ k)^2 ≤ (∑ i ∈ s, p i^2)^k := by
  have h := pow_le_pow_left₀ (Finset.sum_nonneg (fun i hi => pow_nonneg (hp i hi) k))
    (atomMoment_le_sqrt_pow s p hp k hk) 2
  rwa [← pow_mul, Nat.mul_comm k 2, pow_mul,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (p i)))] at h

private theorem sum_atomMoment_le_tsum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i^2)) (k : ℕ) (hk : 2 ≤ k) (s : Finset ι) :
    ∑ i ∈ s, p i^k ≤ (Real.sqrt (∑' i, p i^2))^k :=
  (atomMoment_le_sqrt_pow s p (fun i _ => hp i) k hk).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (hs.sum_le_tsum s (fun i _ => sq_nonneg (p i)))) _)

/-- Arbitrarily indexed atomic part. Summability of the squares is sufficient. -/
theorem tsumAtomMoment_le_sqrt_pow (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i^2)) (k : ℕ) (hk : 2 ≤ k) :
    ∑' i, p i^k ≤ (Real.sqrt (∑' i, p i^2))^k := by
  apply Real.tsum_le_of_sum_le (fun i => pow_nonneg (hp i) _)
  exact sum_atomMoment_le_tsum p hp hs k hk

/-- The infinite moment appearing in the bounds is a convergent nonnegative sum. -/
theorem summable_atomMoment (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i^2)) (k : ℕ) (hk : 2 ≤ k) : Summable (fun i => p i^k) := by
  apply summable_of_sum_le (fun i => pow_nonneg (hp i) k)
  exact sum_atomMoment_le_tsum p hp hs k hk

theorem tsumAtomMoment_sq_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i^2)) (k : ℕ) (hk : 2 ≤ k) :
    (∑' i, p i^k)^2 ≤ (∑' i, p i^2)^k := by
  have h := pow_le_pow_left₀ (tsum_nonneg (fun i => pow_nonneg (hp i) k))
    (tsumAtomMoment_le_sqrt_pow p hp hs k hk) 2
  rwa [← pow_mul, Nat.mul_comm k 2, pow_mul,Real.sq_sqrt (tsum_nonneg (fun i => sq_nonneg (p i)))] at h

/-- Atomic masses can sum to less than one when the length prior has a diffuse part. -/
theorem atom_subprobability (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hm : ∑' i, p i ≤ 1) : Summable (fun i => p i^2) ∧ ∑' i, p i^2 ≤ 1 := by
  have term (i : ι) : p i^2 ≤ p i := by
    rw [sq]
    exact mul_le_of_le_one_right (hp i) ((hs.le_tsum i (fun j _ => hp j)).trans hm)
  have hsq := Summable.of_nonneg_of_le (fun i => sq_nonneg (p i)) term hs
  exact ⟨hsq,(hsq.tsum_le_tsum term hs).trans hm⟩

/-- Product of cycle constraints; fixed coordinates are omitted from the cycle lengths. -/
theorem cycleMoment_sq_le (moment : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hm : ∀ k, 2 ≤ k → moment k ^ 2 ≤ c^k)
    (lengths : Multiset ℕ) (hℓ : ∀ k ∈ lengths, 2 ≤ k) :
    (lengths.map moment).prod ^ 2 ≤ c^lengths.sum := by
  induction lengths using Multiset.induction_on with
  | empty => simp
  | cons k ks ih =>
    have tail := ih (fun j hj => hℓ j (Multiset.mem_cons_of_mem hj))
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,mul_pow,pow_add]
    exact mul_le_mul (hm k (hℓ k (Multiset.mem_cons_self _ _))) tail (sq_nonneg _) (pow_nonneg hc _)

/-- For an even threshold 2d on the number of moved coordinates, the full product
is at most the d-th power of the collision probability. -/
theorem cycleMoment_bound (moment : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ 1)
    (hm : ∀ k, 2 ≤ k → moment k ^ 2 ≤ c^k) (lengths : Multiset ℕ)
    (hℓ : ∀ k ∈ lengths, 2 ≤ k) (d : ℕ) (hmove : 2*d ≤ lengths.sum) :
    (lengths.map moment).prod ≤ c^d := by
  apply le_of_sq_le_sq _ (pow_nonneg hc _)
  rw [← pow_mul, Nat.mul_comm d 2]
  exact (cycleMoment_sq_le moment c hc hm lengths hℓ).trans (pow_le_pow_of_le_one hc hle hmove)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Exact exponent in the squared product estimate, including odd support cardinalities. -/
theorem atomic_cycle_sq_le (σ : Equiv.Perm E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable (fun i => p i^2)) :
    (σ.cycleType.map (fun k => ∑' i, p i^k)).prod^2 ≤ (∑' i, p i^2)^σ.support.card := by
  rw [← Equiv.Perm.sum_cycleType σ]
  exact cycleMoment_sq_le _ _ (tsum_nonneg (fun i => sq_nonneg (p i)))
    (tsumAtomMoment_sq_le p hp hs) _ (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)

/-- Works for finite or countably infinite atoms, including a diffuse remainder. -/
theorem atomic_cycle_bound (σ : Equiv.Perm E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (hm : ∑' i, p i ≤ 1) (d : ℕ) (moved : 2*d ≤ σ.support.card) :
    (σ.cycleType.map (fun k => ∑' i, p i^k)).prod ≤ (∑' i, p i^2)^d := by
  obtain ⟨hsq,hc⟩ := atom_subprobability p hp hs hm
  apply cycleMoment_bound _ (tsum_nonneg (fun i => sq_nonneg (p i))) hc
    (tsumAtomMoment_sq_le p hp hsq) _ (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h) d
  rwa [Equiv.Perm.sum_cycleType]

/-- The fifth-order remainder bound for ten or more moved arcs. -/
theorem atomic_cycle_bound_ten (σ : Equiv.Perm E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (hm : ∑' i, p i ≤ 1) (moved : 10 ≤ σ.support.card) :
    (σ.cycleType.map (fun k => ∑' i, p i^k)).prod ≤ (∑' i, p i^2)^5 :=
  atomic_cycle_bound σ p hp hs hm 5 moved

/-- The fixed-assignment factor of an involution is exactly the collision mass
raised to the number of its 2-cycles. -/
theorem atomic_cycle_involution (σ : Equiv.Perm E) (p : ι → ℝ) (square : σ^2 = 1) :
    (σ.cycleType.map (fun k => ∑' i, p i^k)).prod = (∑' i, p i^2)^σ.cycleType.card := by
  conv_lhs => rw [Equiv.Perm.cycleType_of_pow_prime_eq_one square]
  simp

end LengthPriors
