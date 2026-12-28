import RateCurvature.Polynomial

namespace RateCurvature

noncomputable section

variable {ι : Type*} [Fintype ι]

private lemma rolle_set (T : Finset ℝ) (f g : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hz : ∀ x ∈ T, f x = 0) :
    ∃ U : Finset ℝ, T.card ≤ U.card + 1 ∧ ∀ u ∈ U, g u = 0 := by
  classical
  have hex : ∀ p : ℝ × ℝ, ∃ z : ℝ, p.1 ∈ T → p.2 ∈ T → p.1 < p.2 →
      z ∈ Set.Ioo p.1 p.2 ∧ g z = 0 := by
    intro p
    by_cases h : p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2
    · have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
      obtain ⟨z,hz',he⟩ := exists_deriv_eq_zero h.2.2 hc.continuousOn
        ((hz _ h.1).trans (hz _ h.2.1).symm)
      rw [(hf z).deriv] at he
      exact ⟨z, fun _ _ _ => ⟨hz', he⟩⟩
    · exact ⟨0, fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose pt hp using hex
  let U := ((T ×ˢ T).image pt).filter fun z => g z = 0
  refine ⟨U, Finset.card_le_of_interleaved ?_, fun u hu => (Finset.mem_filter.mp hu).2⟩
  intro x hx y hy hxy _
  obtain ⟨ha,hb⟩ := hp (x,y) hx hy hxy
  exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩, hb⟩, ha⟩

private def mix (r a : ι → ℝ) (x : ℝ) : ℝ := ∑ i, a i * Real.exp (-r i * x)
private def shift (r : ι → ℝ) (c : ℝ) (a : ι → ℝ) (i : ι) := (r i - c) * a i

private lemma mix_deriv (r a : ι → ℝ) (c x : ℝ) :
    HasDerivAt (mix r a) (-c * mix r a x - mix r (shift r c a) x) x := by
  have h : HasDerivAt (mix r a) (∑ i, a i * (Real.exp (-r i * x) * (-r i))) x := by
    simpa only [mix, id_eq, mul_one] using!
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((((hasDerivAt_id x).const_mul (-r i)).exp).const_mul (a i)))
  convert h using 1
  simp only [mix, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold shift
  ring

private lemma pure_count (r : ι → ℝ) (hr : Function.Injective r)
    (j : ι) (k : ℕ) (S : Finset ι) (hs : S.card = k) (a : ι → ℝ)
    (ha : a j ≠ 0) (hz : ∀ i, i ∉ S → a i = 0)
    (T : Finset ℝ) (ht : ∀ x ∈ T, mix r a x = 0) : T.card + 1 ≤ k := by
  classical
  induction k generalizing S a T with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp hs
    exact (ha (hz j (by simp [this]))).elim
  | succ k ih =>
    by_cases h : ∃ i ∈ S, i ≠ j
    · obtain ⟨i,hi,hij⟩ := h
      let b := shift r (r i) a
      have hd (x : ℝ) : HasDerivAt (fun t => Real.exp (r i * t) * mix r a t)
          (-(Real.exp (r i * x) * mix r b x)) x := by
        convert (((hasDerivAt_id x).const_mul (r i)).exp).mul (mix_deriv r a (r i) x) using 1
        · rfl
        simp only [b, id_eq]
        ring
      obtain ⟨U,hu,hv⟩ := rolle_set T _ _ hd (fun x hx => by rw [ht x hx, mul_zero])
      have hcard : (S.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hs]; omega
      have hb : b j ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hr.ne hij.symm)) ha
      have hz' : ∀ l, l ∉ S.erase i → b l = 0 := by
        intro l hl
        by_cases hli : l = i
        · simp [b,shift,hli]
        · simp [b,shift,hz l (fun hls => hl (Finset.mem_erase.mpr ⟨hli,hls⟩))]
      have hh := ih _ hcard b hb hz' U fun x hx => by
        simpa only [neg_eq_zero,mul_eq_zero,(Real.exp_pos _).ne',false_or] using hv x hx
      omega
    · have ht' : T = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have H := ht x hx
        unfold mix at H
        rw [Finset.sum_eq_single j] at H
        · exact mul_ne_zero ha (Real.exp_pos _).ne' H
        · intro i _ hij
          rw [hz i (fun hi => h ⟨i,hi,hij⟩), zero_mul]
        · simp
      simp [ht']

private def stepA (r : ι → ℝ) (c : ℝ) (a b : ι → ℝ) : ι → ℝ := shift r c a + b

private lemma transposed (r a b : ι → ℝ) (c x : ℝ)
    (h : mix r b x ≠ 0) (hd : HasDerivAt (mix r a / mix r b) 1 x) :
    mix r (stepA r c a b) x * mix r b x = mix r a x * mix r (shift r c b) x := by
  have he : mix r (stepA r c a b) x = mix r (shift r c a) x + mix r b x := by
    simp [mix,stepA,add_mul,Finset.sum_add_distrib]
  have hh := hd.unique ((mix_deriv r a c x).div (mix_deriv r b c x) h)
  rw [he]
  field_simp at hh
  linarith

private lemma interlacing (r a b : ι → ℝ) (c : ℝ) (T : Finset ℝ)
    (h : ∀ x, mix r b x ≠ 0) (h' : ∀ x, mix r (shift r c b) x ≠ 0)
    (ht : ∀ x ∈ T, HasDerivAt (mix r a / mix r b) 1 x) :
    ∃ U : Finset ℝ, T.card ≤ U.card + 1 ∧ ∀ x ∈ U,
      HasDerivAt (mix r (stepA r c a b) / mix r (shift r c b)) 1 x := by
  let Q := mix r (stepA r c a b) / mix r (shift r c b)
  have hQ (x : ℝ) : HasDerivAt Q (deriv Q x) x :=
    (((mix_deriv r (stepA r c a b) c x).div
      (mix_deriv r (shift r c b) c x) (h' x)).differentiableAt).hasDerivAt
  let f := fun t => Real.exp (c*t) * (mix r b t * Q t - mix r a t)
  have hd (x : ℝ) : HasDerivAt f
      (Real.exp (c*x) * mix r b x * (deriv Q x - 1)) x := by
    have he : mix r (stepA r c a b) x = mix r (shift r c a) x + mix r b x := by
      simp [mix,stepA,add_mul,Finset.sum_add_distrib]
    have heq : Q x * mix r (shift r c b) x = mix r (shift r c a) x + mix r b x := by
      rw [← he]
      exact div_mul_cancel₀ _ (h' x)
    convert (((hasDerivAt_id x).const_mul c).exp).mul
      (((mix_deriv r b c x).mul (hQ x)).sub (mix_deriv r a c x)) using 1
    · rfl
    · simp only [id_eq,Pi.sub_apply,Pi.mul_apply]
      linear_combination Real.exp (c*x) * heq
  have hz (x : ℝ) (hx : x ∈ T) : f x = 0 := by
    have e := transposed r a b c x (h x) (ht x hx)
    unfold f Q
    rw [Pi.div_apply, ← mul_div_assoc, mul_comm (mix r b x), e, mul_div_cancel_right₀ _ (h' x)]
    ring
  obtain ⟨U,hu,hv⟩ := rolle_set T _ _ hd hz
  refine ⟨U,hu,fun x hx => ?_⟩
  have eq := (mul_eq_zero.mp (hv x hx)).resolve_left (mul_ne_zero (Real.exp_pos _).ne' (h x))
  exact (sub_eq_zero.mp eq) ▸ hQ x

private lemma mix_pos (r b : ι → ℝ) (S : Finset ι) (hs : S.Nonempty)
    (hb : ∀ i ∈ S, 0 < b i) (hz : ∀ i, i ∉ S → b i = 0) (x : ℝ) :
    mix r b x ≠ 0 := by
  apply ne_of_gt
  unfold mix
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hz i hi,zero_mul])]
  exact Finset.sum_pos (fun i hi => mul_pos (hb i hi) (Real.exp_pos _)) hs

private lemma slope_count (r : ι → ℝ) (hr : Function.Injective r)
    (k : ℕ) (S : Finset ι) (hs : S.card = k) (hn : S.Nonempty) (a b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 < b i) (hz : ∀ i, i ∉ S → b i = 0)
    (T : Finset ℝ) (ht : ∀ x ∈ T, HasDerivAt (mix r a / mix r b) 1 x) :
    T.card + 2 ≤ Fintype.card ι + k := by
  classical
  induction k generalizing S a b T with
  | zero => exact ((Finset.card_pos.mpr hn).ne' hs).elim
  | succ k ih =>
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S r hn
    have h := mix_pos r b S hn hb hz
    let d := shift r (r j) b
    let e := stepA r (r j) a b
    have hd : ∀ i, i ∉ S.erase j → d i = 0 := by
      intro i hi
      by_cases hij : i = j
      · simp [d,shift,hij]
      · simp [d,shift,hz i (fun hi' => hi (Finset.mem_erase.mpr ⟨hij,hi'⟩))]
    have hc : (S.erase j).card = k := by rw [Finset.card_erase_of_mem hj,hs]; omega
    by_cases hne : (S.erase j).Nonempty
    · have hp : ∀ i ∈ S.erase j, 0 < d i := by
        intro i hi
        obtain ⟨hij,hS⟩ := Finset.mem_erase.mp hi
        exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (hmin i hS) (hr.ne hij.symm))) (hb i hS)
      obtain ⟨U,hu,hv⟩ := interlacing r a b (r j) T h (mix_pos r d _ hne hp hd) ht
      have hh := ih _ hc hne e d hp hd U hv
      omega
    · have hd0 : ∀ i, d i = 0 := fun i => hd i fun hi => hne ⟨i,hi⟩
      have he : e j ≠ 0 := by simpa [e,stepA,shift] using (hb j hj).ne'
      have hh := pure_count r hr j _ Finset.univ rfl e he (by simp) T fun x hx => by
        have hzero : mix r d x = 0 := by simp [mix,hd0]
        have heq : mix r e x * mix r b x = mix r a x * mix r d x :=
          transposed r a b (r j) x (h x) (ht x hx)
        rw [hzero, mul_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_right (h x)
      rw [Finset.card_univ] at hh
      omega

/-- Distinct real zeros of the second derivative for an arbitrary finite rate support. -/
theorem support_curvature_zero_count {β : ℝ} (hβ : 0 < β)
    (w r : ι → ℝ) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i)
    (hi : Function.Injective r) (j : ι) (hj : 0 < r j) (T : Finset ℝ)
    (hT : ∀ x ∈ T, deriv (deriv (gammaDistance β (finiteMoment w r 0))) x = 0) :
    T.card + 2 ≤ Fintype.card ι + (Finset.univ.filter fun i => 0 < r i).card := by
  let a := fun i => β * w i
  let b := fun i => w i * r i
  let S := Finset.univ.filter fun i => 0 < r i
  have hn : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hb : ∀ i ∈ S, 0 < b i :=
    fun i h => mul_pos (hw i) (Finset.mem_filter.mp h).2
  have hz : ∀ i, i ∉ S → b i = 0 := by
    intro i h
    have h0 : r i ≤ 0 := le_of_not_gt (fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
    simp [b,le_antisymm h0 (hr i)]
  have ha : mix r a = fun t => β * finiteMoment w r 0 t := by
    funext t
    simp [mix,finiteMoment,a,Finset.mul_sum,mul_assoc]
  have he : mix r b = finiteMoment w r 1 := by
    funext t
    simp [mix,finiteMoment,b,mul_right_comm]
  apply slope_count r hi _ S rfl hn a b hb hz T
  intro x hx
  have h1 := mix_pos r b S hn hb hz x
  rw [he] at h1
  have h0 := finiteLaplace_pos w r j hw x
  have eq := hT x hx
  rw [finite_gamma_second_derivative hβ.ne' w r j hw x] at eq
  unfold gammaCurvature at eq
  have ez := (mul_eq_zero.mp eq).resolve_left (by positivity)
  rw [ha,he]
  convert ((finiteMoment_derivative w r 0 x).const_mul β).div
    (finiteMoment_derivative w r 1 x) h1 using 1
  · norm_num
    field_simp
    linarith

end
end RateCurvature
