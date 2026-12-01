module
public import PathPolynomial
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
@[expose] public section
namespace DistanceBenchmark
open Polynomial NetworkDistances MultisetReconstruction LevelTwo.SerialDiamonds

/-- Extremal lengths recovered by subtracting the known pendant arm. -/
theorem quotient_extrema (arm residual : ℕ[X]) (ha : arm ≠ 0) (hr : residual ≠ 0) :
    (arm * residual).natTrailingDegree - arm.natTrailingDegree = residual.natTrailingDegree ∧
    (arm * residual).natDegree - arm.natDegree = residual.natDegree := by
  rw [natTrailingDegree_mul ha hr, natDegree_mul ha hr]
  omega

/-- The coefficient ledger has precisely the lengths of literal vertex-simple paths. -/
theorem support_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (s t : V) (k : ℕ) :
    k ∈ (histogram G s t).support ↔ k ∈ spectrum G s t := by
  classical
  simp only [histogram, mem_support_iff, finsetSum_coeff, coeff_X_pow, ne_eq,
    Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h
    by_contra bad
    apply h
    intro p
    have hn : k ≠ p.val.length := fun eq => bad ⟨p.val,p.property,eq.symm⟩
    simp [hn]
  · rintro ⟨l,hl,rfl⟩ h
    simpa using h (⟨l,hl⟩ : Paths G s t)

/-- On a bridge, the reconstructed residual has the same two extreme lengths as its
    full histogram quotient. The extra X is the crossing edge. -/
theorem bridge_update {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s u : V) (v t : W)
    (ha : histogram G s u ≠ 0) (hr : histogram H v t ≠ 0) :
    let arm := X * histogram G s u
    let old := histogram (bridge G H u v) (.inl s) (.inr t)
    old.natTrailingDegree - arm.natTrailingDegree = (histogram H v t).natTrailingDegree ∧
    old.natDegree - arm.natDegree = (histogram H v t).natDegree := by
  dsimp only
  rw [histogram_bridge]
  exact quotient_extrema _ _ (mul_ne_zero X_ne_zero ha) hr

theorem occurrence_count {V : Type*} [Fintype V] (G : SimpleGraph V) (s t : V) :
    (histogram G s t).eval 1 = Fintype.card (Paths G s t) := by
  classical
  simp [histogram, eval_finsetSum]

noncomputable abbrev serial (t : ℕ) := histogram (graph t) (.inl ()) (.inr (terminal t))

theorem serial_occurrences (t : ℕ) : (serial t).eval 1 = 4^t := by
  rw [serial,serial_histogram]
  simp

theorem serial_coeff (t k : ℕ) :
    (serial t).coeff k =
    if 3*t+1 ≤ k then 2^t * t.choose (k-(3*t+1)) else 0 := by
  have form : serial t = X^(3*t+1) * (C (2^t : ℕ) * (1+X)^t) := by
    rw [serial,serial_histogram, mul_pow, mul_pow, ←pow_mul, pow_succ, map_pow]
    norm_num
    ring
  rw [form,coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_C_mul,coeff_one_add_X_pow]
    rfl
  · rfl

theorem serial_support (t : ℕ) : (serial t).support = Finset.Icc (3*t+1) (4*t+1) := by
  ext k
  rw [mem_support_iff, serial_coeff,Finset.mem_Icc]
  split_ifs with h
  · simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and,
       false_or, Nat.choose_eq_zero_iff,not_lt]
    omega
  · simp [h]

theorem serial_bins (t : ℕ) : (serial t).support.card = t+1 := by
  rw [serial_support,Nat.card_Icc]
  omega

end DistanceBenchmark
