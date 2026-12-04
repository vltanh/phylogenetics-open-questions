import WeightedSmall.Defs

namespace WeightedSmall
open scoped BigOperators

theorem base_cyclic (a b c : ℕ) :
    baseKernel a b c + baseKernel b c a + baseKernel c a b =
      if a = b ∧ b = c then 0 else 1 := by
  unfold baseKernel
  split_ifs <;> simp only [baseDisplays] at * <;> norm_num at * <;> omega

theorem base_symmetric (a b c : ℕ) : baseKernel a b c = baseKernel b a c := by
  have h : baseDisplays a b c ↔ baseDisplays b a c := by
    unfold baseDisplays
    omega
  simp only [baseKernel,h]

theorem mean_cyclic {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K : σ → σ → σ → ℝ) :
    mean p (fun a b c => K b c a) = mean p K := by
  classical
  unfold mean
  rw [Finset.sum_comm]
  congr 1
  ext b
  rw [Finset.sum_comm]
  congr 1
  ext c
  congr 1
  ext a
  ring

theorem mean_add {σ : Type*} [Fintype σ]
    (p : σ → ℝ) (K L : σ → σ → σ → ℝ) :
    mean p (fun a b c => K a b c + L a b c) = mean p K + mean p L := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem base_moment {k : ℕ} (p : Fin k → ℝ) :
    3 * mean p (fun a b c => baseKernel a.val b.val c.val) =
      (∑ i, p i)^3 - ∑ i, (p i)^3 := by
  classical
  let K := fun a b c : Fin k => baseKernel a.val b.val c.val
  have cyc := mean_cyclic p K
  have cyc2 := mean_cyclic p (fun a b c => K b c a)
  have hcyc : mean p (fun a b c => K a b c + K b c a + K c a b) =
      3 * mean p K := by
    simp only [mean_add, cyc2, cyc]
    ring
  have hpoint (a b c : Fin k) : K a b c + K b c a + K c a b =
      1 - if a = b ∧ b = c then 1 else 0 := by
    dsimp [K]
    rw [base_cyclic]
    by_cases h : a = b ∧ b = c
    · rcases h with ⟨rfl,rfl⟩; simp
    · have hv : ¬(a.val = b.val ∧ b.val = c.val) := by
        simpa only [Fin.ext_iff] using h
      simp [h,hv]
  rw [← hcyc]
  simp_rw [hpoint]
  unfold mean
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have htotal : (∑ a, ∑ b, ∑ c, p a * p b * p c) = (∑ i, p i)^3 := by
    calc
      _ = (∑ a, ∑ b, p a * p b) * ∑ c, p c := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = (∑ i, p i)^3 := by
        rw [pow_succ, pow_two]
        have hpair : (∑ a, ∑ b, p a * p b) = (∑ a, p a) * (∑ b, p b) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
        rw [hpair]
  have hdiag : (∑ a, ∑ b, ∑ c,
      p a * p b * p c * (if a = b ∧ b = c then (1 : ℝ) else 0)) =
      ∑ i, (p i)^3 := by
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [show ∀ b c : Fin k, (a = b ∧ b = c) ↔ (b = a ∧ c = a) by
      intro b c; constructor <;> rintro ⟨rfl,rfl⟩ <;> simp]
    simp [ite_and, pow_succ, mul_assoc]
  rw [htotal,hdiag]

theorem odd_moment {k : ℕ} (hk : 0 < k) :
    mean (fun _ : Fin k => (1 : ℝ) / k)
      (fun a b c => baseKernel a.val b.val c.val) = oddRatio k := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := base_moment (fun _ : Fin k => (1 : ℝ) / k)
  have hsum : (∑ _ : Fin k,(1 : ℝ)/k)=1 := by simp [hkR]
  have hc : (∑ _ : Fin k,((1 : ℝ)/k)^3)=1/(k : ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hkR] <;> ring
  rw [hsum,hc] at h
  unfold oddRatio
  linarith

theorem push_mass {h : ℕ} (c a b : ℝ) (F : ℕ → ℝ) :
    (∑ s : EvenSlot h, evenMass h c a b s * F (macroIndex s)) =
      (∑ i : Fin h, c * F i.val) + (a+b) * F h := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, evenMass, macroIndex]
  ring

theorem even_moment (h : ℕ) (c a b : ℝ) (hsum : h*c+a+b=1) :
    3 * mean (evenMass h c a b) evenKernel =
      1 - h*c^3 - (a+b)^3 + 3*a*b^2 := by
  classical
  let P : Fin (h+1) → ℝ := Fin.lastCases (a+b) (fun _ => c)
  have push (F : ℕ → ℝ) :
      (∑ s : EvenSlot h, evenMass h c a b s * F (macroIndex s)) =
        ∑ i : Fin (h+1), P i * F i.val := by
    rw [push_mass, Fin.sum_univ_castSucc]
    simp [P]
  have hbase : mean (evenMass h c a b)
      (fun s t u => baseKernel (macroIndex s) (macroIndex t) (macroIndex u)) =
      mean P (fun i j k => baseKernel i.val j.val k.val) := by
    unfold mean
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [push]
    calc
      _ = ∑ s, evenMass h c a b s * ∑ j, P j * ∑ k, P k *
          baseKernel (macroIndex s) j.val k.val := by
        apply Finset.sum_congr rfl
        intro s _
        rw [push (fun t => ∑ k, P k * baseKernel (macroIndex s) t k.val)]
      _ = _ := push (fun s => ∑ j, P j * ∑ k, P k * baseKernel s j.val k.val)
  have hbonus : mean (evenMass h c a b)
      (fun s t u => if s = Sum.inr true ∧ t = Sum.inr true ∧
          u = Sum.inr false then 1 else 0) = a*b^2 := by
    simp [mean, Fintype.sum_sum_type, Fintype.sum_bool, evenMass, pow_two]
    ring
  have hm := base_moment P
  have hP : (∑ i, P i) = 1 := by
    rw [Fin.sum_univ_castSucc]
    simpa [P,add_assoc] using hsum
  have hPc : (∑ i, (P i)^3) = h*c^3+(a+b)^3 := by
    rw [Fin.sum_univ_castSucc]
    simp [P]
  change 3 * mean (evenMass h c a b) (fun s t u =>
    baseKernel (macroIndex s) (macroIndex t) (macroIndex u) +
      if s = Sum.inr true ∧ t = Sum.inr true ∧ u = Sum.inr false then 1 else 0) = _
  rw [mean_add, hbase, hbonus, mul_add, hm, hP,hPc]
  ring

theorem denominator_pos (h : ℕ) : 0 < denominator h := by
  unfold denominator
  positivity

theorem optimal_even_stochastic (h : ℕ) :
    (∀ s, 0 ≤ optimalEvenMass h s) ∧ ∑ s, optimalEvenMass h s = 1 := by
  have hd := denominator_pos h
  constructor
  · intro s
    rcases s with i | b
    · simp [optimalEvenMass,evenMass]; positivity
    · cases b <;> simp [optimalEvenMass,evenMass] <;> positivity
  · simp [optimalEvenMass, evenMass, Fintype.sum_sum_type,
      Fintype.sum_bool, denominator]
    have hd' : (h : ℝ)*Real.sqrt 5+3 ≠ 0 := ne_of_gt hd
    field_simp [hd'] <;> ring

theorem optimal_even_moment (h : ℕ) :
    mean (optimalEvenMass h) evenKernel = evenRatio h := by
  have hs : (Real.sqrt (5 : ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt (5 : ℝ))^3=5*Real.sqrt 5 := by
    calc
      _ = (Real.sqrt (5 : ℝ))^2*Real.sqrt 5 := by ring
      _ = _ := by rw [hs]
  have hd : denominator h ≠ 0 := ne_of_gt (denominator_pos h)
  have hn : (h : ℝ)*(Real.sqrt 5/denominator h) +
      1/denominator h+2/denominator h=1 := by
    field_simp [hd] <;> simp [denominator] <;> ring
  have hm := even_moment h (Real.sqrt 5/denominator h)
    (1/denominator h) (2/denominator h) hn
  change 3*mean (optimalEvenMass h) evenKernel = _ at hm
  have hu : 1-(h : ℝ)*(Real.sqrt 5/denominator h)^3-
      (1/denominator h+2/denominator h)^3+
      3*(1/denominator h)*(2/denominator h)^2 =
      1-5/denominator h^2 := by
    have hnum : (h : ℝ)*(Real.sqrt 5)^3+15=5*denominator h := by
      rw [hs3]
      unfold denominator
      ring
    calc
      _ = 1-((h : ℝ)*(Real.sqrt 5)^3+15)/denominator h^3 := by
        field_simp [hd] <;> ring
      _ = 1-(5*denominator h)/denominator h^3 := by rw [hnum]
      _ = _ := by field_simp [hd] <;> ring
  rw [hu] at hm
  unfold evenRatio
  linarith

theorem even_strict_improvement (h : ℕ) : oddRatio (h+1) < evenRatio h := by
  have hs : (Real.sqrt (5 : ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs3 : Real.sqrt (5 : ℝ) < 3 := by nlinarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hd := denominator_pos h
  have hp : (0 : ℝ) < h+1 := by positivity
  have hd2 : 5*((h : ℝ)+1)^2 < denominator h^2 := by
    unfold denominator
    nlinarith [mul_nonneg hh (show 0 < 6*Real.sqrt (5 : ℝ)-10 by nlinarith).le]
  unfold oddRatio evenRatio
  push_cast
  have hfrac : 5/denominator h^2 < 1/((h : ℝ)+1)^2 := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hp)).2
    simpa using hd2
  linarith

theorem two_node_ratio : evenRatio 0 = 4/27 := by
  norm_num [evenRatio,denominator]

end WeightedSmall
