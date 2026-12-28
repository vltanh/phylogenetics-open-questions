import ScaleDesign.Compression

open Set
namespace ScaleDesign

theorem hasDerivAt_value_affine {M : Sym2} (H : Sym2) (hdet : det M ≠ 0) :
    HasDerivAt (fun t : ℝ => value (affine M H t))
      (-quad H (zx M) (zy M)) 0 := by
  have hA : HasDerivAt (fun t : ℝ => M.a+t*H.a) H.a 0 := by
    simpa only [one_mul, mul_one, zero_add] using! (hasDerivAt_const (0:ℝ) M.a).add ((hasDerivAt_id (0:ℝ)).mul_const H.a)
  have hB : HasDerivAt (fun t : ℝ => M.b+t*H.b) H.b 0 := by
    simpa only [one_mul, mul_one, zero_add] using! (hasDerivAt_const (0:ℝ) M.b).add ((hasDerivAt_id (0:ℝ)).mul_const H.b)
  have hD : HasDerivAt (fun t : ℝ => M.d+t*H.d) H.d 0 := by
    simpa only [one_mul, mul_one, zero_add] using! (hasDerivAt_const (0:ℝ) M.d).add ((hasDerivAt_id (0:ℝ)).mul_const H.d)
  have h := ((hA.add hD).add (hB.const_mul 2)).div
    ((hA.mul hD).sub (hB.pow 2)) (by simpa [det] using hdet)
  convert h using 1
  · ext t
    rfl
  · dsimp [quad,zx,zy,det]
    field_simp
    ring

theorem right_derivative_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hmin : ∀ t ∈ Icc (0:ℝ) 1, f 0 ≤ f t) : 0 ≤ d := by
  have hl : IsLocalMinOn f (Icc (0:ℝ) 1) 0 :=
    (show IsMinOn f (Icc (0:ℝ) 1) 0 from hmin).isLocalMinOn
  have ht : (1:ℝ) ∈ posTangentConeAt (Icc (0:ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simpa [segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)]
  simpa using hl.hasFDerivWithinAt_nonneg hf.hasDerivWithinAt.hasFDerivWithinAt ht

theorem optimum_certificate {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i=C)
    (hopt : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∑ i, w' i=C) →
      value (info M u v w) ≤ value (info M u v w')) :
    ∃ x y rate : ℝ, Certificate M u v w x y rate := by
  classical
  let I := info M u v w
  let x := zx I
  let y := zy I
  let rate := (∑ k, w k*score (u k) (v k) x y)/C
  have hI : PD I := info_pd hM u v w hw
  have hd : det I ≠ 0 := ne_of_gt (pd_det hI)
  have hrate : C*rate = ∑ k, w k*score (u k) (v k) x y := by
    dsimp [rate]
    field_simp [ne_of_gt hC]
  have hub : ∀ i, score (u i) (v i) x y ≤ rate := by
    intro i
    let H : Sym2 :=
      ⟨C*(u i)^2-∑ k, w k*(u k)^2,
       C*u i*v i-∑ k, w k*u k*v k,
       C*(v i)^2-∑ k, w k*(v k)^2⟩
    let wt := fun (t:ℝ) k => (1-t)*w k + t*C*(if k=i then 1 else 0)
    have hmix : ∀ t, info M u v (wt t)=affine I H t := by
      intro t
      apply Sym2.ext <;>
        simp [info,affine,I,H,wt,add_mul,mul_add,sub_mul,mul_sub,
          mul_ite,ite_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc] <;> ring
    have hmin : ∀ t ∈ Icc (0:ℝ) 1,
        value (affine I H 0) ≤ value (affine I H t) := by
      intro t ht
      have hwt : ∀ k, 0 ≤ wt t k := by
        intro k
        dsimp [wt]
        apply add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hw k))
        apply mul_nonneg (mul_nonneg ht.1 (le_of_lt hC))
        split_ifs <;> norm_num
      have hsum : (∑ k, wt t k)=C := by
        simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp
        <;> ring
      have hh := hopt (wt t) hwt hsum
      simpa [hmix,affine,I] using hh
    have hnonneg := right_derivative_nonneg (hasDerivAt_value_affine H hd) hmin
    have hquad : quad H x y = C*score (u i) (v i) x y -
        ∑ k, w k*score (u k) (v k) x y := by
      have hq := quad_info M u v w x y
      dsimp [quad,info,score] at hq
      dsimp [H,quad,score]
      nlinarith [hq]
    change 0 ≤ -quad H x y at hnonneg
    rw [hquad,← hrate] at hnonneg
    nlinarith
  have hactive : ∀ i, 0 < w i → score (u i) (v i) x y=rate := by
    have hz : (∑ i, w i*(rate-score (u i) (v i) x y))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs]
      linarith [hrate]
    have hn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ w i*(rate-score (u i) (v i) x y) :=
      fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hub i))
    intro i hi
    have he := (Finset.sum_eq_zero_iff_of_nonneg hn).1 hz i (Finset.mem_univ i)
    have he' := (mul_eq_zero.mp he).resolve_left (ne_of_gt hi)
    linarith
  exact ⟨x,y,rate,canonical_solves hd,hub,hactive⟩

set_option maxHeartbeats 700000 in
theorem continuous_value_on_simplex {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn (fun p : ι → ℝ => value (info M u v (fun i => C*p i)))
      (stdSimplex ℝ ι) := by
  have ha : Continuous (fun p : ι → ℝ => M.a + ∑ k, C*p k*(u k)^2) := by
    apply continuous_const.add
    apply continuous_finsetSum
    exact fun i _ => (continuous_const.mul (continuous_apply i)).mul continuous_const
  have hb : Continuous (fun p : ι → ℝ => M.b + ∑ k, C*p k*u k*v k) := by
    apply continuous_const.add
    apply continuous_finsetSum
    exact fun i _ => ((continuous_const.mul (continuous_apply i)).mul continuous_const).mul continuous_const
  have hd : Continuous (fun p : ι → ℝ => M.d + ∑ k, C*p k*(v k)^2) := by
    apply continuous_const.add
    apply continuous_finsetSum
    exact fun i _ => (continuous_const.mul (continuous_apply i)).mul continuous_const
  unfold value
  apply ContinuousOn.div
  · exact ((ha.add hd).add (continuous_const.mul hb)).continuousOn
  · exact ((ha.mul hd).sub (hb.pow 2)).continuousOn
  · intro p hp
    exact ne_of_gt (pd_det (info_pd hM u v (fun i => C*p i)
      (fun i => mul_nonneg hC (hp.1 i))))

theorem exists_two_scale_optimizer {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Sym2} (hM : PD M) (u v : ι → ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ i j : ι, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k=C) →
        value (pairInfo M (u i) (v i) (u j) (v j) α β) ≤ value (info M u v w) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨p,hp,hpmin⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn
    ⟨Pi.single i₀ 1, single_mem_stdSimplex ℝ i₀⟩
    (continuous_value_on_simplex hM u v (le_of_lt hC))
  let w : ι → ℝ := fun i => C*p i
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg (le_of_lt hC) (hp.1 i)
  have hs : ∑ i, w i=C := by
    simp [w,← Finset.mul_sum,hp.2]
  have hopt : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∑ i, w' i=C) →
      value (info M u v w) ≤ value (info M u v w') := by
    intro w' hw' hs'
    let p' : ι → ℝ := fun i => w' i/C
    have hp' : p' ∈ stdSimplex ℝ ι := by
      constructor
      · exact fun i => div_nonneg (hw' i) (le_of_lt hC)
      · dsimp [p']
        rw [← Finset.sum_div,hs',div_self (ne_of_gt hC)]
    have hh := hpmin hp'
    have hcancel : ∀ i, C*(w' i/C)=w' i := by
      intro i
      field_simp [ne_of_gt hC]
    simpa [w,p',hcancel] using hh
  obtain ⟨x,y,rate,hc⟩ := optimum_certificate hM u v w hw hC hs hopt
  obtain ⟨i,j,α,β,hα,hβ,hab,he⟩ := compress_certificate hM u v w hw hC hs hc
  exact ⟨i,j,α,β,hα,hβ,hab,fun w' hw' hs' => he.trans_le (hopt w' hw' hs')⟩

theorem ratio_minimum_candidates (n₀ n₁ q₀ q₁ q₂ C t : ℝ)
    (ht : t ∈ Icc (0:ℝ) C)
    (hden : ∀ s ∈ Icc (0:ℝ) C, q₀+q₁*s+q₂*s^2 ≠ 0)
    (hmin : ∀ s ∈ Icc (0:ℝ) C,
      (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2) ≤ (n₀+n₁*s)/(q₀+q₁*s+q₂*s^2)) :
    t=0 ∨ t=C ∨ n₁*q₀-n₀*q₁-2*n₀*q₂*t-n₁*q₂*t^2=0 := by
  by_cases h0 : t=0
  · exact Or.inl h0
  by_cases hC : t=C
  · exact Or.inr (Or.inl hC)
  have ht0 : 0<t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have htC : t<C := lt_of_le_of_ne ht.2 hC
  have hl : IsLocalMin (fun s : ℝ => (n₀+n₁*s)/(q₀+q₁*s+q₂*s^2)) t :=
    (show IsMinOn (fun s : ℝ => (n₀+n₁*s)/(q₀+q₁*s+q₂*s^2))
      (Icc (0:ℝ) C) t from hmin).isLocalMin (Icc_mem_nhds ht0 htC)
  have hn : HasDerivAt (fun s : ℝ => n₀+n₁*s) n₁ t := by
    simpa only [one_mul, mul_one, zero_add] using! (hasDerivAt_const t n₀).add ((hasDerivAt_id t).const_mul n₁)
  have hq : HasDerivAt (fun s : ℝ => q₀+q₁*s+q₂*s^2) (q₁+2*q₂*t) t := by
    convert ((hasDerivAt_const t q₀).add ((hasDerivAt_id t).const_mul q₁)).add
      (((hasDerivAt_id t).pow 2).const_mul q₂) using 1 <;> first | rfl | (norm_num; ring)
  have hz := hl.hasDerivAt_eq_zero (hn.div hq (hden t ht))
  have hnz := (div_eq_zero_iff).1 hz
  have he : n₁*(q₀+q₁*t+q₂*t^2)-(n₀+n₁*t)*(q₁+2*q₂*t)=0 :=
    hnz.resolve_right (pow_ne_zero 2 (hden t ht))
  exact Or.inr (Or.inr (by simpa [ratio_derivative_numerator] using he))

end ScaleDesign
