module
public import ObservedEwens.Conditioning
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

public noncomputable section
namespace ObservedEwens
open scoped BigOperators
variable {n : ℕ} {Y : Type*} [Fintype Y]

private def score (r : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ y, r y * v y
  map_add' v u := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum, mul_left_comm]

private theorem exact_center (A : Channel n Y) (r : Y → ℝ) (a : ℝ) :
    (∀ t : ℝ, 0 < t → ∑ y, r y * observed A t y = a) ↔
      ∀ k : ℕ, ∑ y, (r y - a) * (numerator A y).coeff k = 0 := by
  calc
    _ ↔ (∀ t : ℝ, 0 < t → ∑ y, r y * observed A t y = a * ∑ y, observed A t y) :=
      forall_congr' fun t => forall_congr' fun ht => by simp [(probability_law A ht).2]
    _ ↔ (∀ k : ℕ, ∑ y, r y * (numerator A y).coeff k =
        a * ∑ y, (numerator A y).coeff k) := exact_size_iff A Finset.univ r a
    _ ↔ _ := forall_congr' fun k => by simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_zero]

/-- A randomized test of exact size has power above its size against q precisely
when q lies outside the linear span of the null coefficient columns. -/
theorem power_iff (A : Channel n Y) (q : Y → ℝ) (hq : ∑ y, q y = 1)
    {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    (∃ r : Y → ℝ, (∀ y, 0 ≤ r y ∧ r y ≤ 1) ∧
      (∀ t : ℝ, 0 < t → ∑ y, r y * observed A t y = a) ∧ a < ∑ y, r y * q y) ↔
    q ∉ Submodule.span ℝ (Set.range (fun k : ℕ => fun y => (numerator A y).coeff k)) := by
  classical
  let col (k : ℕ) (y : Y) := (numerator A y).coeff k
  constructor
  · rintro ⟨r, _, hexact, hpower⟩ hmem
    let φ := score (fun y => r y - a)
    have hker : Submodule.span ℝ (Set.range col) ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact (exact_center A r a).mp hexact k
    have he : ∑ y, (r y - a) * q y = 0 := hker hmem
    rw [show (∑ y, (r y-a)*q y) = (∑ y, r y*q y) - a by
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hq]] at he
    linarith
  · intro h
    obtain ⟨φ,hqφ,hker⟩ := Submodule.exists_le_ker_of_notMem h
    let g (y : Y) := φ (Pi.single y 1) / φ q
    have expansion (v : Y → ℝ) : ∑ y, g y * v y = φ v / φ q := by
      have hv : (∑ y, v y • Pi.single y (1 : ℝ)) = v := by
        ext z
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      conv_rhs => rw [← hv, map_sum]
      simp only [g, div_mul_eq_mul_div, ← Finset.sum_div, map_smul, smul_eq_mul]
      simp [mul_comm]
    have g0 (k : ℕ) : ∑ y, g y * col k y = 0 := by
      rw [expansion]
      have : φ (col k) = 0 := hker (Submodule.subset_span (Set.mem_range_self k))
      simp [this]
    let B := 1 + ∑ i, |g i|
    have hB : 0 < B := by dsimp [B]; positivity
    let ε := min a (1-a) / B
    have hε : 0 < ε := div_pos (lt_min h₀ (sub_pos.mpr h₁)) hB
    have heg (i : Y) : |ε * g i| ≤ min a (1-a) := by
      rw [abs_mul, abs_of_pos hε]
      have hi : |g i| ≤ B := by
        have := Finset.single_le_sum (f := fun y => |g y|) (fun y _ => abs_nonneg (g y))
          (Finset.mem_univ i)
        dsimp [B]
        linarith
      exact (mul_le_mul_of_nonneg_left hi hε.le).trans_eq (div_mul_cancel₀ _ hB.ne')
    refine ⟨fun y => a + ε*g y, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨hl,hu⟩ := abs_le.mp (heg y)
      constructor <;> linarith [min_le_left a (1-a),min_le_right a (1-a)]
    · apply (exact_center A _ a).2
      intro k
      simp only [add_sub_cancel_left, mul_assoc, ← Finset.mul_sum]
      change ε * (∑ y, g y * col k y) = 0
      simp [g0]
    · have he := expansion q
      simp only [div_self hqφ] at he
      simp [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hq, he, hε]

end ObservedEwens
