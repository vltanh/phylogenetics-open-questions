module
public import LibraryTrace.Mass
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

variable {k B : ℕ} {width : Layout k}

lemma mass_library_products (v : Weights width) (lib : Fin B → Backbone width) :
    mass (fun i j x y => v i j x y * libraryWeights lib i j x y) =
    ∑ b, mass (fun i j x y => v i j x y * contribution (lib b) i j x y) := by
  unfold mass libraryWeights
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    simp only [mul_sum]
  · simp [h]

lemma score_library (lib : Fin B → Backbone width) (t : Trace width) :
    score (libraryWeights lib) t = ∑ b, score (contribution (lib b)) t := by
  have h := mass_library_products (fun i j x y => if t.column i x = t.column j y then 1 else 0) lib
  simpa only [mass, score, ite_mul, one_mul, zero_mul] using h

lemma score_le_squares (w : Weights width) (t : Trace width) :
    score w t ≤ mass (fun i j x y => w i j x y ^ 2) := by
  unfold score mass
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · exact Nat.le_self_pow (by decide) _
    · exact Nat.zero_le _
  · exact le_rfl

lemma product_le_certificate (v : Weights width) (b : Backbone width) (D : ℕ)
    (hd : ∀ i j x y, i < j → 0 < contribution b i j x y → b.count i * b.count j ≤ D) :
    (mass (fun i j x y => v i j x y * contribution b i j x y) : ℚ) ≤ D * certificate b v := by
  unfold mass certificate
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, mul_sum, mul_ite, mul_zero]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hp : 0 < contribution b i j x y
    · have hi : 0 < b.count i := by
        by_contra! h0
        simp [contribution,Nat.eq_zero_of_le_zero h0] at hp
      have hj : 0 < b.count j := by
        by_contra! h0
        simp [contribution,Nat.eq_zero_of_le_zero h0] at hp
      have he : (b.count i : ℚ) * b.count j ≤ D := by exact_mod_cast hd i j x y h hp
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (D : ℚ)]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · simp [Nat.eq_zero_of_le_zero (not_lt.mp hp)]
  · simp [h]

theorem weighted_certificate {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (D : Fin B → ℕ)
    (hd : ∀ b i j x y, i < j → 0 < contribution (lib b) i j x y →
      (lib b).count i * (lib b).count j ≤ D b) :
    (mass (fun i j x y => libraryWeights lib i j x y ^ 2) : ℚ) ≤
      ∑ b, (D b : ℚ) * certificate (lib b) (libraryWeights lib) := by
  simp only [sq, mass_library_products, Nat.cast_sum]
  exact sum_le_sum fun b _ => product_le_certificate _ _ _ (hd b)

theorem projected_optima {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B)
    («local» : Fin B → Trace width)
    (hlocal : ∀ b (other : Trace width),
      score (contribution (library b)) other ≤ score (contribution (library b)) («local» b)) :
    ∃ b : Fin B, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / (B : ℚ) ≤
        (score (libraryWeights library) («local» b) : ℚ) := by
  have : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => score (libraryWeights library) («local» i))
    univ_nonempty
  refine ⟨b,fun t => (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  norm_cast
  calc
    _ = ∑ i, score (contribution (library i)) t := score_library library t
    _ ≤ ∑ _i : Fin B, score (libraryWeights library) («local» b) := by
      refine sum_le_sum fun i _ => (hlocal i t).trans (le_trans ?_ (hb i (mem_univ _)))
      rw [score_library]
      exact single_le_sum (f := fun j => score (contribution (library j)) («local» i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = _ := by simp

end LibraryTrace
