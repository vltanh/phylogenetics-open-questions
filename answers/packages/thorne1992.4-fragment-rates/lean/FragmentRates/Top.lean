module
public import FragmentRates.Infer
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem low (r k a s : ℝ) :
    (C a * denom r k + C ((1-s-a)*(1-r)*(1-k)) * X).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_C_mul_le _ _).trans
    unfold denom
    refine natDegree_sub_le _ _ |>.trans (max_le (by simp) ?_)
    simpa only [pow_one] using natDegree_C_mul_X_pow_le (theta r k) 1
  simpa only [pow_one] using natDegree_C_mul_X_pow_le ((1-s-a)*(1-r)*(1-k)) 1

theorem immortal_top (r k : ℝ) (hr : 0 < r) (hk : k < 1) :
    (immortal r k).natDegree = 1 ∧ (immortal r k).leadingCoeff = -((1-k)*r) := by
  have h : (1 : Poly).natDegree < (C r * X).natDegree := by
    rw [natDegree_one,natDegree_C_mul_X _ hr.ne']
    decide
  unfold immortal
  rw [natDegree_C_mul (sub_pos.mpr hk).ne',natDegree_sub_eq_right_of_natDegree_lt h,
    natDegree_C_mul_X _ hr.ne',leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_sub_of_degree_lt' (degree_lt_degree h),leadingCoeff_C_mul_X]
  simp

theorem link_top (r k a s : ℝ) (d : ℕ) (hr : 0 < r) (hk : k < 1) (hs : 0 < s) :
    (kernel r k a s d).natDegree = d+2 ∧
      (kernel r k a s d).leadingCoeff = s*(-((1-k)*r)) := by
  obtain ⟨n,c⟩ := immortal_top r k hr hk
  have hv : immortal r k ≠ 0 := fun e => by simp [e] at n
  have h : (C s * X^(d+1)*immortal r k).natDegree = d+2 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hs.ne') (pow_ne_zero _ X_ne_zero)) hv,
      natDegree_C_mul_X_pow _ _ hs.ne',n]
  have f := lt_of_le_of_lt (low r k a s) (show 1 < (C s * X^(d+1)*immortal r k).natDegree
    by rw [h]; omega)
  unfold kernel
  rw [natDegree_add_eq_right_of_natDegree_lt f,leadingCoeff_add_of_degree_lt (degree_lt_degree f),
    h,leadingCoeff_mul,c,leadingCoeff_C_mul_X_pow]
  exact ⟨rfl,rfl⟩

theorem numerator (r k a : ℝ) (l : List Block) (hr : 0 < r) (hk : k < 1) :
    (immortal r k * lengths (kernel r k a (survives k a)) l).natDegree =
      1 + (l.map (fun b => b.last+2)).sum ∧
    |(immortal r k * lengths (kernel r k a (survives k a)) l).leadingCoeff| =
      leading r k a l.length := by
  obtain ⟨n,c⟩ := immortal_top r k hr hk
  have h : 0 < survives k a := Real.exp_pos _
  have u := mul_pos (sub_pos.mpr hk) hr
  induction l with
  | nil => simp [lengths,n,c,leading,abs_of_pos u]
  | cons b l ih =>
    obtain ⟨d,g⟩ := link_top r k a (survives k a) b.last hr hk h
    have ne : kernel r k a (survives k a) b.last ≠ 0 := fun e => by simp [e] at d
    have f : immortal r k * lengths (kernel r k a (survives k a)) l ≠ 0 := by
      intro e
      have y := ih.1
      rw [e,natDegree_zero] at y
      omega
    rw [lengths,mul_left_comm,natDegree_mul ne f,d,ih.1,leadingCoeff_mul,abs_mul,g,abs_mul,
      abs_neg,abs_of_pos h,abs_of_pos u,ih.2]
    simp only [List.map_cons,List.sum_cons,List.length_cons,leading]
    constructor
    · omega
    rw [pow_succ _ (l.length+1),pow_succ (survives k a)]
    ring

theorem singletons (k a s : ℝ) (l : List Block) (unit : ∀ b ∈ l, b.last = 0) :
    (immortal 0 k * lengths (kernel 0 k a s) l).natDegree ≤ l.length := by
  have h : (immortal 0 k).natDegree = 0 := by simp [immortal]
  induction l with
  | nil => simp [lengths,h]
  | cons b l ih =>
    have t : (kernel 0 k a s 0).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le (low _ _ _ _)
      apply natDegree_mul_le.trans
      simpa [h] using natDegree_C_mul_X_pow_le s 1
    rw [lengths,mul_left_comm,List.length_cons,unit b (by simp)]
    have u := ih (fun c m => unit c (by simp [m]))
    exact natDegree_mul_le.trans (by omega)

theorem parameters (r k a t j b : ℝ) (m : ℕ) (hm : 0 < m)
    (hr : 0 ≤ r) (rl : r < 1) (ht : 0 ≤ t) (tl : t < 1)
    (hk : 0 < k) (ka : k < a) (al : a < 1) (hj : 0 < j) (jb : j < b) (bl : b < 1)
    (pole_eq : theta r k = theta t j) (empty : (1-k)*a^m = (1-j)*b^m)
    (eq : leading r k a m = leading t j b m) : r = t ∧ k = j ∧ a = b := by
  have rt : r = t := by
    rcases lt_trichotomy r t with h|h|h
    · exact False.elim ((leading_order r k a t j b m hr h tl hk ka al hj jb bl pole_eq empty).ne eq)
    · exact h
    exact False.elim ((leading_order t j b r k a m ht h rl hj jb bl hk ka al
      pole_eq.symm empty.symm).ne eq.symm)
  subst t
  unfold theta at pole_eq
  have kj := mul_right_cancel₀ (sub_pos.mpr rl).ne' (add_left_cancel pole_eq)
  subst j
  have p := mul_left_cancel₀ (sub_pos.mpr (ka.trans al)).ne' empty
  refine ⟨rfl,rfl,?_⟩
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((pow_lt_pow_left₀ h (hk.trans ka).le hm.ne').ne p)
  · exact h
  exact False.elim ((pow_lt_pow_left₀ h (hk.trans jb).le hm.ne').ne p.symm)

end FragmentRates
