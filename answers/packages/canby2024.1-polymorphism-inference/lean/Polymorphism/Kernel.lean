module
public import Polymorphism.Series
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I J : Type} [Fintype I] [Fintype J]

def avg (P : Matrix I I ℝ) (f : I → ℝ) (x : I) := ∑ y, P x y * f y

lemma avg_mono {P : Matrix I I ℝ} (hp : ∀ i j, 0 ≤ P i j)
    {f g : I → ℝ} (h : ∀ y, f y ≤ g y) (x : I) : avg P f x ≤ avg P g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hp x y)

lemma avg_comp (P Q : Matrix I I ℝ) (f : I → ℝ) (x : I) :
    avg (P * Q) f x = avg P (avg Q f) x := by
  simp only [avg, Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma massOne (a : ℝ) : HasSum (poissonMass a) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  simp only [← mul_div_assoc] at h
  exact h

lemma massPos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poissonMass a n := by
  unfold poissonMass
  positivity

variable [DecidableEq I] [DecidableEq J]

lemma avg_id (f : I → ℝ) (x : I) : avg 1 f x = f x := by
  simp [avg, Matrix.one_apply]

lemma avg_series (Q : Matrix I I ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (x : I) (f : I → ℝ) :
    HasSum (fun n => poissonMass (r*t) n * avg (transitionTerm Q r n) f x)
      (avg (kernel Q r t) f x) := by
  rw [transitionExp _ _ _ hr]
  simp only [avg, mul_sum, ← mul_assoc]
  exact hasSum_sum fun y _ => (uniformSum Q r t hr x y).mul_right (f y)

lemma entry_series (Q : Matrix I I ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) (x y : I) :
    HasSum (fun n => poissonMass (r*t) n * transitionTerm Q r n x y)
      (kernel Q r t x y) := by
  rw [transitionExp _ _ _ hr]
  exact uniformSum Q r t hr x y

lemma stochasticStep {Q : Matrix I I ℝ} {r : ℝ} (good : stochasticGenerator Q)
    (hr : 0 < r) (dominates : ∀ x, -(Q x x) ≤ r) :
    1 + r⁻¹ • Q ∈ Matrix.rowStochastic ℝ I := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_,?_⟩
  · intro i k
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases e : i = k
    · subst k
      simp only [↓reduceIte]
      rw [← div_eq_inv_mul, add_div' _ _ _ hr.ne']
      exact div_nonneg (by linarith [dominates i]) hr.le
    simp only [e, ↓reduceIte, zero_add]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (good.1 i k e)
  intro i
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, good.2 i]
  simp

lemma stochasticKernel {Q : Matrix I I ℝ} (good : stochasticGenerator Q)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    kernel Q r t ∈ Matrix.rowStochastic ℝ I := by
  let b := r + ∑ x, |Q x x|
  have hb : 0 < b := by unfold b; positivity
  have hstep := stochasticStep good hb (by
    intro x
    have h := single_le_sum (f := fun z => |Q z z|) (fun i _ => abs_nonneg _) (mem_univ x)
    unfold b
    linarith [neg_le_abs (Q x x)])
  have htj (n : ℕ) : transitionTerm Q b n ∈ Matrix.rowStochastic ℝ I := pow_mem hstep n
  rw [transitionExp _ _ _ hr, ← transitionExp _ b _ hb]
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_,?_⟩
  · intro i j
    rw [← (entry_series Q hb t i j).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (massPos (mul_nonneg hb.le ht) n)
      (Matrix.nonneg_of_mem_rowStochastic (htj n))
  intro i
  have s := avg_series Q hb t i (fun _ => 1)
  simp only [avg, mul_one, Matrix.sum_row_of_mem_rowStochastic (htj _)] at s
  exact s.unique (massOne _)

def Related (R : I → J → Prop) (f : I → ℝ) (g : J → ℝ) :=
  ∀ i j, R i j → f i ≤ g j

lemma couple {Q : Matrix I I ℝ} {D : Matrix J J ℝ} {R : I → J → Prop}
    {r u b t : ℝ} (hr : 0 < r) (hu : 0 < u) (hb : 0 < b) (ht : 0 ≤ t)
    (step : ∀ f g, Related R f g → Related R (avg (1 + b⁻¹ • Q) f) (avg (1 + b⁻¹ • D) g))
    (f : I → ℝ) (g : J → ℝ) (link : Related R f g) :
    Related R (avg (kernel Q r t) f) (avg (kernel D u t) g) := by
  have powers : ∀ n, Related R (avg (transitionTerm Q b n) f)
      (avg (transitionTerm D b n) g) := by
    intro n
    induction n with
    | zero => simpa [transitionTerm, avg_id, funext_iff, Related] using link
    | succ n ih =>
      intro i j h
      unfold transitionTerm
      rw [pow_succ',pow_succ',avg_comp,avg_comp]
      exact step _ _ ih _ _ h
  intro i j h
  rw [transitionExp _ _ _ hr, transitionExp _ _ _ hu, ← transitionExp _ b _ hb,
    ← transitionExp D b _ hb]
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (powers n i j h)
    (massPos (mul_nonneg hb.le ht) n)) (avg_series Q hb t i f) (avg_series D hb t j g)

end Polymorphism
