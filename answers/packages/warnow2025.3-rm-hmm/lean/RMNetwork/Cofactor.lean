module
public import RMNetwork.Maclaurin
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical

private lemma erased_sum {k : ℕ} (M : Table k)
    (hM : probabilityTable M) (i : Fin k) :
    (∑ σ : Equiv.Perm (Fin k), ∏ j ∈ univ.erase i, M (σ j) j) ≤
      (∏ j ∈ univ.erase i, ∑ a, M a j) := by
  let p (j : Fin k) := ∑ a, M a j
  let s := univ.erase i
  let w (j : ↥s) (a : Fin k) := M a j.val
  let e (σ : Equiv.Perm (Fin k)) (j : ↥s) := σ j.val
  have inj : Function.Injective e := by
    intro σ τ h
    have rest (j : Fin k) (hj : j ≠ i) : σ j = τ j :=
      congrFun h ⟨j,mem_erase.mpr ⟨hj,mem_univ j⟩⟩
    apply Equiv.ext
    intro j
    by_cases hj : j = i
    · subst j
      obtain ⟨a,ha⟩ := τ.surjective (σ i)
      by_cases hi : a = i
      · subst a
        exact ha.symm
      · exact (hi (σ.injective ((rest a hi).trans ha))).elim
    · exact rest j hj
  calc
    _ ≤ ∑ x : ↥s → Fin k, ∏ j, w j (x j) := by
      refine sum_le_sum_of_injOn e inj.injOn (subset_univ _) ?_ ?_
      · exact fun σ _ => (prod_coe_sort s (fun j => M (σ j) j)).ge
      · exact fun x _ _ => prod_nonneg fun j _ => hM.1 _ _
    _ = ∏ j ∈ univ.erase i, p j := by
      rw [← Fintype.prod_sum (κ := fun _ : ↥s => Fin k) w]
      exact prod_coe_sort s p

private lemma gradient_bound {k : ℕ} (alphabet : 2 ≤ k) (M B : Table k)
    (hM : probabilityTable M) (ε : ℝ) (hB : ∀ i j, |B i j| ≤ ε) :
    |∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : ℝ) *
      ∑ i, (∏ j ∈ univ.erase i, M (σ j) j) * B (σ i) i| ≤ ((k : ℝ) / (k:ℝ)^(k-1)) * ε := by
  let g (σ : Equiv.Perm (Fin k)) (i : Fin k) := ∏ j ∈ univ.erase i, M (σ j) j
  have nn (σ i) : 0 ≤ g σ i := prod_nonneg fun _ _ => hM.1 _ _
  have he : 0 ≤ ε := by
    let i : Fin k := ⟨0,by omega⟩
    exact (abs_nonneg _).trans (hB i i)
  calc
    _ ≤ ∑ σ, ∑ i, g σ i * ε := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
      have sign : |((σ.sign : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
      rw [abs_mul, sign, one_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (nn σ i)]
      exact mul_le_mul_of_nonneg_left (hB _ _) (nn σ i)
    _ = ∑ i, (∑ σ, g σ i) * ε := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ ≤ (∑ i, ∏ j ∈ univ.erase i, ∑ a, M a j) * ε := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (erased_sum M hM i) he
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mass_maclaurin alphabet (fun j => ∑ a, M a j) ?_ ?_) he
      · exact fun j => sum_nonneg fun a _ => hM.1 a j
      · rw [sum_comm]
        exact hM.2

private lemma det_derivative {k : ℕ} (M : ℝ → Table k) (B : Table k) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun u => M u i j) (B i j) t) :
    HasDerivAt (fun u => (M u).det)
      (∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : ℝ) *
        ∑ i, (∏ j ∈ univ.erase i, M t (σ j) j) * B (σ i) i) t := by
  simp_rw [Matrix.det_apply']
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i u => M u (σ i) i) (f' := fun i => B (σ i) i) (fun i _ => h (σ i) i))

theorem detErrorSharp {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ ((k : ℝ) / (k:ℝ)^(k-1)) * ε := by
  let B := A - A'
  let M : ℝ → Table k := fun t i j => t * B i j + A' i j
  have h (t : ℝ) (i j : Fin k) : HasDerivAt (fun u => M u i j) (B i j) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (B i j)).add_const (A' i j))
  have hd (t : ℝ) := det_derivative M B t (h t)
  have hc : Continuous (fun t => (M t).det) := continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope (fun t => (M t).det) zero_lt_one hc.continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  have m0 : M 0 = A' := by ext; simp [M]
  have m1 : M 1 = A := by ext; simp [M,B]
  rw [(hd t).deriv, m1, m0, sub_zero, div_one] at eq
  have hp : probabilityTable (M t) := by
    constructor
    · intro i j
      change 0 ≤ t * (A i j - A' i j) + A' i j
      linarith only [mul_nonneg ht.1.le (hA.1 i j),
        mul_nonneg (sub_nonneg.mpr ht.2.le) (hA'.1 i j)]
    · simp only [M,B,Matrix.sub_apply,sum_add_distrib, ← mul_sum, sum_sub_distrib,hA.2,hA'.2]
      ring
  rw [← eq]
  exact gradient_bound alphabet (M t) B hp ε close

lemma looseConstant {k : ℕ} (alphabet : 2 ≤ k) :
    (k : ℝ) / (k:ℝ)^(k-1) ≤ detConstant k := by
  have hk : 1 < (k:ℝ) := by exact_mod_cast alphabet
  have hp := sub_pos.mpr hk
  unfold detConstant
  calc
    _ ≤ (k:ℝ)/((k:ℝ)-1)^(k-1) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hp.le (by linarith) _)
    _ ≤ _ := div_le_div_of_nonneg_right (le_self_pow₀ hk.le (by decide)) (by positivity)

theorem detError {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ detConstant k * ε := by
  let i : Fin k := ⟨0,by omega⟩
  have he := (abs_nonneg _).trans (close i i)
  refine (detErrorSharp alphabet A A' hA hA' ε close).trans ?_
  exact mul_le_mul_of_nonneg_right (looseConstant alphabet) he

end RMLogDet
