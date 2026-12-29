module
public import RandomTreeDistance.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

variable {X : Type} [Fintype X]

private theorem flip_one (p Z : X → ℝ) (unit : ∀ x, |Z x| = 1) (zero : avg p Z = 0)
    (f : ℝ → ℝ) :
    avg p (fun x => f (Z x)) = avg p (fun x => f (-Z x)) := by
  apply sub_eq_zero.mp
  rw [← avg_sub]
  have point (x : X) : f (Z x) - f (-Z x) = (f 1 - f (-1)) * Z x := by
    rcases (abs_eq zero_le_one).mp (unit x) with h | h
    · rw [h,mul_one]
    · rw [h,neg_neg]
      ring
  simp_rw [point]
  rw [avg_mul,zero,mul_zero]

private theorem flip_sum (p Z : X → ℝ) (unit : ∀ x, |Z x| = 1) (zero : avg p Z = 0)
    (k : ℕ) (f : ℝ → ℝ) :
    avg (iid p k) (fun ω => f (∑ i, Z (ω i))) =
    avg (iid p k) (fun ω => f (-(∑ i, Z (ω i)))) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have split (g : ℝ → ℝ) :
        avg (iid p (k+1)) (fun ω => g (∑ i, Z (ω i))) =
        avg p (fun x => avg (iid p k) (fun ω => g (Z x + ∑ i, Z (ω i)))) := by
      unfold avg iid
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => X)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, mul_sum, mul_assoc]
    rw [split f,split (fun z => f (-z))]
    rw [flip_one p Z unit zero (fun z => avg (iid p k) (fun ω => f (z + ∑ i, Z (ω i))))]
    apply congrArg (avg p)
    funext x
    simpa only [neg_add] using ih (fun z => f (-Z x + z))

private theorem product_moments (p Z : X → ℝ) (hp : law p) (unit : ∀ x, |Z x| = 1)
    (r : ℝ) (mean : avg p Z = r) (k : ℕ) :
    let w := fun x => 1-r*Z x
    avg (iid p k) (iid w k) = (1-r^2)^k ∧
    avg (iid p k) (fun ω => (iid w k ω)^2) = (1-r^2)^k ∧
    avg (fun x => p x*w x) Z = 0 := by
  intro w
  have sq (x : X) : Z x ^ 2 = 1 := by rw [← sq_abs,unit,one_pow]
  have first : avg p w = 1-r^2 := by
    unfold w
    rw [avg_sub,hp.const,avg_mul,mean]
    ring
  have second : avg p (fun x => (w x)^2) = 1-r^2 := by
    have id (x : X) : w x ^ 2 = (1+r^2) - (2*r)*Z x := by
      unfold w
      rw [sub_sq,mul_pow,sq]
      ring
    simp_rw [id]
    rw [avg_sub,hp.const,avg_mul,mean]
    ring
  constructor
  · exact (avg_prod p w k).trans (by rw [first])
  constructor
  · have h := avg_prod p (fun x => (w x)^2) k
    rw [second] at h
    refine Eq.trans ?_ h
    apply congrArg (avg (iid p k))
    funext ω
    exact (prod_pow univ 2 (fun i => w (ω i))).symm
  · calc
      _ = avg p (fun x => Z x - r) := by
        apply sum_congr rfl
        intro x _
        unfold w
        rw [mul_assoc,sub_mul,one_mul,mul_assoc,← pow_two,sq,mul_one]
      _ = 0 := by rw [avg_sub,hp.const,mean,sub_self]

private theorem power_lower (r : ℝ) (small : r^2 ≤ 1/2) (k : ℕ) :
    Real.exp (-2 * k * r^2) ≤ (1-r^2)^k := by
  have pos : 0 < 1-r^2 := by linarith
  have step := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at step
  have inv : (1-r^2)⁻¹ ≤ 1+2*r^2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr small)]
  rw [show -2 * (k:ℝ) * r^2 = k*(-2*r^2) by ring,Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ k
  exact (Real.exp_le_exp.mpr (by linarith only [step,inv] : -2*r^2 ≤ Real.log (1-r^2))).trans_eq
    (Real.exp_log pos)

private theorem sign_bound (p Z : X → ℝ) (hp : law p) (unit : ∀ x, |Z x| = 1)
    (r : ℝ) (mean : avg p Z = r) (k : ℕ)
    (good : (Fin k → X) → Prop) [DecidablePred good] (pos : ∀ ω, good ω → 0 < ∑ i, Z (ω i)) :
    avg (iid p k) (fun ω => if good ω then 1 else 0) ≤ 1 - (1-r^2)^k / 4 := by
  let w := fun x => 1-r*Z x
  let W := iid w k
  let S := fun ω : Fin k → X => ∑ i, Z (ω i)
  let H := fun z : ℝ => if 0 < z then (1:ℝ) else 0
  obtain ⟨first,second,zero⟩ := product_moments p Z hp unit r mean k
  have tilted (f : ℝ → ℝ) :
      avg (iid p k) (fun ω => W ω * f (S ω)) =
      avg (iid (fun x => p x * w x) k) (fun ω => f (S ω)) := by
    simp only [avg,W,iid,prod_mul_distrib,mul_assoc]
  have equal : avg (iid p k) (fun ω => W ω * H (S ω)) =
      avg (iid p k) (fun ω => W ω * H (-S ω)) := by
    rw [tilted H, tilted (fun z => H (-z))]
    exact flip_sum _ Z unit zero k H
  have point (ω : Fin k → X) : (if good ω then (1:ℝ) else 0) ≤
      1 - (1/2)*W ω + (1/4)*(W ω)^2 +
        (1/2)*(W ω*H (S ω) - W ω*H (-S ω)) := by
    by_cases h : 0 < S ω
    · have hn : ¬ 0 < -S ω := by linarith
      simp only [H,h,hn,ite_true,ite_false]
      split <;> linarith only [sq_nonneg (W ω)]
    · have bad : ¬ good ω := fun a => h (pos ω a)
      simp only [H,h,bad,ite_false]
      split <;> linarith only [sq_nonneg (W ω - 2),sq_nonneg (W ω)]
  have est := (hp.iid_law k).mono point
  change avg (iid p k) W = _ at first
  change avg (iid p k) (fun ω => (W ω)^2) = _ at second
  rw [avg_add,avg_add,avg_sub,(hp.iid_law k).const,avg_mul,avg_mul,avg_mul,
    avg_sub,first,second,equal] at est
  linarith only [est]

theorem diameterObstruction {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (i j : V) (k : ℕ) (ne : i ≠ j) (hk : 0 < k)
    (small : Real.exp (-T.distance i j) ^ 2 ≤ 1/2) :
    T.allFiniteProbability k ≤ 1 - Real.exp (-2 * k * Real.exp (-T.distance i j) ^ 2) / 4 := by
  let good := fun ω : Fin k → T.EdgeSigns =>
    ∀ a b, a ≠ b → 0 < T.correlation ω a b
  have pos (ω : Fin k → T.EdgeSigns) (h : good ω) :
      0 < ∑ l, T.pairSign (ω l) i j := by
    have e := h i j ne
    rw [WeightedTree.correlation] at e
    simpa using (lt_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mp e
  have z := sign_bound T.siteMass (fun x => T.pairSign x i j) T.site_law
    (fun x => T.pair_unit x i j) _ (T.pair_mean i j) k good pos
  have eq : T.allFiniteProbability k =
      avg (iid T.siteMass k) (fun ω => if good ω then 1 else 0) := by
    simp [WeightedTree.allFiniteProbability,WeightedTree.sampleProbability,
      avg,good,sum_filter,WeightedTree.siteSamplesMass,iid]
  rw [eq]
  exact z.trans (sub_le_sub_left (div_le_div_of_nonneg_right (power_lower _ small k)
    (by norm_num)) _)

end RandomTreeDistance
