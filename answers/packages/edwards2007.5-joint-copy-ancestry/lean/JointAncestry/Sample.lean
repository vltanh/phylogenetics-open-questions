module

public import JointAncestry.SampleDefs
public import JointAncestry.Laws

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem posterior_law {T X : Type*} [Fintype T] [Fintype X] (prior : Law T)
    (sample : T → Law X) (n : ℕ) (xs : Fin n → X)
    (h : 0 < evidence prior sample n xs) :
    (∀ t, 0 ≤ posterior prior sample n xs t) ∧
    (∑ t, posterior prior sample n xs t) = 1 ∧
    (∀ t, evidence prior sample n xs * posterior prior sample n xs t =
      prior.prob t * (∏ i, (sample t).prob (xs i))) := by
  refine ⟨fun t => div_nonneg (mul_nonneg (prior.positive t)
    ((independent (sample t) n).positive xs)) h.le,?_,?_⟩
  · unfold posterior
    rw [← Finset.sum_div]
    exact div_self h.ne'
  · intro t
    unfold posterior
    rw [mul_div_cancel₀ _ h.ne']
    rfl

theorem likelihood_factorization {X : Type*} [Fintype X] (p : Law X) (n : ℕ)
    (f : X → ℝ) :
    avg (independent p n) (fun xs => ∏ i, f (xs i)) = (avg p f)^n := by
  simp only [avg,independent,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => p.prob x * f x)]
  simp

theorem exponential_bound {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 2) (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) (h : d ≤ avg p f) :
    avg p (fun x => Real.exp (-(d/8) * f x)) ≤ Real.exp (-(d^2/16)) := by
  have ha : avg p (fun x => Real.exp (-(d/8) * f x)) ≤
      avg p (fun x => -(d/8) * f x + (1+d^2/16)) := by
    apply avg_mono
    intro x _
    have he : |-(d/8) * f x| ≤ d/4 := by
      rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < d/8)]
      linarith [mul_le_mul_of_nonneg_left (hb x) hd.le]
    have he' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (le_trans he (by linarith)))).2
    have hj := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hj
    linarith
  rw [avg_affine] at ha
  linarith [mul_le_mul_of_nonneg_left h hd.le,Real.add_one_le_exp (-(d^2/16))]

theorem tail {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ)
    (hb : ∀ x, |f x| ≤ 2) (d : ℝ) (hd : 0 < d) (hu : d ≤ 2) (h : d ≤ avg p f)
    (n : ℕ) :
    risk (independent p n) (underestimate f n) ≤ Real.exp (-((n : ℝ)*d^2/16)) := by
  let g := fun x => Real.exp (-(d/8) * f x)
  have he : risk (independent p n) (underestimate f n) ≤
      avg (independent p n) (fun xs => ∏ i, g (xs i)) := by
    apply avg_mono
    intro x _
    dsimp [g]
    rw [← Real.exp_sum,← Finset.mul_sum]
    split
    · rename_i e
      exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) e)
    · exact (Real.exp_pos _).le
  rw [likelihood_factorization] at he
  have hnn : 0 ≤ avg p g := Finset.sum_nonneg fun x _ =>
    mul_nonneg (p.positive x) (Real.exp_pos _).le
  have hi := pow_le_pow_left₀ hnn (exponential_bound p f hb d hd hu h) n
  rw [← Real.exp_natCast_mul,show (n:ℝ) * -(d^2/16) = -((n:ℝ)*d^2/16) by ring] at hi
  exact he.trans hi

theorem risk_union {X I : Type*} [Fintype X] [Fintype I] (p : Law X)
    (bad : I → X → Prop) (u : ℝ) (h : ∀ i, risk p (bad i) ≤ u) :
    risk p (fun x => ∃ i, bad i x) ≤ (Fintype.card I : ℝ) * u := by
  calc
    _ ≤ avg p (fun x => ∑ i, if bad i x then (1:ℝ) else 0) := by
      apply avg_mono
      intro x _
      split
      · rename_i he
        obtain ⟨i,hi⟩ := he
        have hh := Finset.single_le_sum (f := fun j => if bad j x then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
        simpa only [hi,ite_true] using hh
      · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    _ = ∑ i, risk p (bad i) := by
      simp only [risk,avg,Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _ : I, u := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem contrast_mean {S : Type*} [Fintype S] (p : Law (Genome S)) (x y z : S) :
    avg p (contrast x y z) = pair p x y - pair p x z := by
  simp only [avg,contrast,pair,mul_sub,Finset.sum_sub_distrib]

theorem contrast_bound {S : Type*} (x y z : S) (g : Genome S) : |contrast x y z g| ≤ 2 := by
  have hs : ∀ a, |spin a| ≤ 1 := by rintro (_|(_|_)) <;> norm_num [spin]
  have h : ∀ j, |spin (g x)*spin (g j)| ≤ 1 := by
    intro j
    rw [abs_mul]
    exact le_trans (mul_le_mul (hs _) (hs _) (abs_nonneg _) zero_le_one) (by norm_num)
  exact le_trans (abs_sub _ _) (by linarith [h y,h z])


end JointAncestry
end
