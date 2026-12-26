module
public import RMNetwork.LogDet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter
open scoped Classical

private def perturb (k : ℕ) (t : ℝ) : Table k :=
  fun i j => if i = j then 1/(k:ℝ) - t else t / ((k:ℝ) - 1)

private lemma perturb_law {k : ℕ} (alphabet : 2 ≤ k) (t : ℝ)
    (ht : 0 ≤ t) (small : t ≤ 1/(k:ℝ)) : probabilityTable (perturb k t) := by
  have hk : 1 < (k : ℝ) := by exact_mod_cast alphabet
  have pos := sub_pos.mpr hk
  constructor
  · intro i j
    unfold perturb
    split
    · exact sub_nonneg.mpr small
    · exact div_nonneg ht pos.le
  · have row (i : Fin k) : ∑ j, perturb k t i j = 1 / (k:ℝ) := by
      rw [← sum_erase_add _ _ (mem_univ i)]
      have e : ∑ j ∈ univ.erase i, perturb k t i j =
          ∑ _j ∈ univ.erase i, t / ((k:ℝ) - 1) :=
        sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
      rw [e, sum_const, nsmul_eq_mul]
      have count : (univ.erase i).card = k - 1 := by simp
      rw [count, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ pos.ne']
      simp [perturb]
    simp_rw [row]
    have hn : (k:ℝ) ≠ 0 := (zero_lt_one.trans hk).ne'
    simp [hn]

private lemma moved_other {k : ℕ} (σ : Equiv.Perm (Fin k)) (ne : σ ≠ 1) (i : Fin k) :
    ∃ j ∈ univ.erase i, σ j ≠ j := by
  have moved : ∃ j, σ j ≠ j := by
    by_contra! h
    exact ne (Equiv.Perm.ext h)
  obtain ⟨j,hj⟩ := moved
  by_cases e : j = i
  · subst j
    exact ⟨σ i, mem_erase.mpr ⟨hj, mem_univ _⟩, fun h => hj (σ.injective h)⟩
  exact ⟨j, mem_erase.mpr ⟨e, mem_univ _⟩, hj⟩

private lemma perturb_derivative (k : ℕ) :
    HasDerivAt (fun t => (perturb k t).det) (-((k : ℝ) / (k : ℝ)^(k-1))) 0 := by
  let B : Table k := fun i j => if i = j then -1 else 1 / ((k:ℝ)-1)
  have grad (i j : Fin k) : HasDerivAt (fun t => perturb k t i j) (B i j) 0 := by
    by_cases h : i = j
    · simpa only [perturb, B, ite_eq_left h] using
        (hasDerivAt_id' (0:ℝ)).const_sub (1/(k:ℝ))
    · simpa only [perturb, B, ite_eq_right h] using
        (hasDerivAt_id' (0:ℝ)).div_const ((k:ℝ)-1)
  have d : HasDerivAt (fun t => (perturb k t).det)
      (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, perturb k 0 (σ j) j) * B (σ i) i) 0 := by
    simp_rw [Matrix.det_apply']
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.const_mul
    simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := univ)
      (f := fun i t => perturb k t (σ i) i) (f' := fun i => B (σ i) i)
      (fun i _ => grad (σ i) i))
  apply d.congr_deriv
  rw [sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp [B, perturb, div_eq_mul_inv]
  · intro σ _ ne
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨j,hj,h⟩ := moved_other σ ne i
    exact mul_eq_zero_of_left (prod_eq_zero hj (by simp [perturb, h])) _
  · simp

theorem detOptimal {k : ℕ} (alphabet : 2 ≤ k) (C : ℝ)
    (lip : ∀ A A' : Table k, probabilityTable A → probabilityTable A' →
      ∀ ε : ℝ, (∀ i j, |A i j - A' i j| ≤ ε) → |A.det - A'.det| ≤ C * ε) :
    (k : ℝ) / (k : ℝ)^(k-1) ≤ C := by
  have hk : (2:ℝ) ≤ k := by exact_mod_cast alphabet
  have bound : 1 ≤ (k:ℝ)-1 := by linarith
  have pos : 0 < 1/(k:ℝ) := one_div_pos.mpr (by linarith)
  have lim := (perturb_derivative k).tendsto_slope_zero_right.abs
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/(k:ℝ)^(k-1))] at lim
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT pos] with t ht
  have near (i j : Fin k) : |perturb k t i j - perturb k 0 i j| ≤ t := by
    by_cases e : i = j
    · simp [perturb, e, abs_of_pos ht.1]
    · have nn : 0 ≤ t / ((k:ℝ)-1) := div_nonneg ht.1.le (zero_le_one.trans bound)
      simpa [perturb, e, abs_of_nonneg nn] using div_le_self ht.1.le bound
  rw [zero_add, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
  exact lip _ _ (perturb_law alphabet t ht.1.le ht.2.le)
    (perturb_law alphabet 0 le_rfl pos.le) t near

end RMLogDet
