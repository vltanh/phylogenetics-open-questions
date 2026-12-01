module
public import Dollo.Defs
public noncomputable section
namespace Dollo
open Filter Set
open scoped BigOperators Topology

theorem lattice_gap (M r n : ℕ) (hr : 3*r<M) (hn : M<n) :
    mean M/(n+1:ℝ)<1/3 ∧ (1:ℝ)/3≤mean M-r := by
  have hn' : (M:ℝ)<n := by exact_mod_cast hn
  have hr' : (3:ℝ)*r+1≤M := by exact_mod_cast (show 3*r+1≤M by omega)
  unfold mean
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr; linarith
  · linarith

theorem one_coin_identity (p q A B : ℝ) :
    slope p q 1 A B=(p-q)*(A-B) := by unfold slope; ring

theorem general_derivative (n r : ℕ) (hn : n>0) (p₀ c q : ℝ) :
    let p := pLine n p₀ c q
    HasDerivAt (blend n r p₀ c)
      (slope p q c (mass (n-1) r p) (prev (n-1) r p)) q := by
  -- Differentiate the finite binomial sum; terms with neighboring indices
  -- cancel. The extra Bernoulli term leaves minus the mass at r.
  sorry

theorem fixed_derivative (M r n : ℕ) (hn : n>0) (hr : r≤n) (q : ℝ)
    (hp : 0<pLine n (mean M/n) 1 q) (hp1 : pLine n (mean M/n) 1 q<1) :
    let p := pLine n (mean M/n) 1 q
    deriv (blend n r (mean M/n) 1) q =
      (p-q)*mass n r p*(mean M-q-r)/(n*p*(1-p)) := by
  have hd := (general_derivative n r hn (mean M/n) 1 q).deriv
  rw [hd,one_coin_identity]
  -- For 0 ≤ r ≤ n the two adjacent n−1 masses are the n-mass times
  -- (n-r)/(n(1-p)) and r/(np); this includes the two endpoint masses.
  sorry

theorem derivative_sign (p q b n λ r : ℝ) (hpq : q<p) (hb : 0<b)
    (hn : 0<n) (hp : 0<p) (hp1 : p<1) :
    (0<(p-q)*b*(λ-q-r)/(n*p*(1-p)) ↔ r<λ-q) ∧
    ((p-q)*b*(λ-q-r)/(n*p*(1-p))<0 ↔ λ-q<r) := by
  have hd : 0<n*p*(1-p) := by positivity
  have ht : 0<(p-q)*b := mul_pos (sub_pos.mpr hpq) hb
  constructor
  · rw [lt_div_iff₀ hd,zero_mul,mul_pos_iff_of_pos_left ht]; linarith
  · rw [div_lt_iff₀ hd,zero_mul,mul_neg_iff_of_pos_left ht]; linarith

theorem interpolation_endpoints (n r : ℕ) (hn : 0<n) (p₀ c h : ℝ)
    (hh : pLine n p₀ c h=h) :
    blend n r p₀ c 0=cdf n r p₀ ∧ blend n r p₀ c h=cdf (n+1) r h := by
  constructor
  · simp [blend,pLine]
  · simp only [blend,hh]
    -- Condition a Bin(n+1,h) variable on the final coin by Pascal's recurrence.
    sorry

theorem cdf_at_or_after (n r : ℕ) (p : ℝ) (h : n≤r) : cdf n r p=1 := by
  unfold cdf
  have eq : (∑ k ∈ Finset.range (n+1), mass n k p) =
      ∑ k ∈ Finset.range (r+1), mass n k p := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    simp only [Finset.mem_range,not_lt] at hk
    simp [mass,Nat.choose_eq_zero_of_lt (by omega : n<k)]
  rw [←eq]
  have e := (add_pow p (1-p) n).symm
  rw [show p+(1-p)=1 by ring,one_pow] at e
  simpa [mass,mul_comm,mul_assoc,mul_left_comm] using e

theorem adjacent_order (M r n : ℕ) (hM : 0<M) (hn : M<n) :
    (3*r<M → fixed M r n < fixed M r (n+1)) ∧
    (M≤3*r → fixed M r (n+1) ≤ fixed M r n) ∧
    (M≤3*r → r≤n → fixed M r (n+1) < fixed M r n) := by
  let h := mean M/(n+1:ℝ)
  let g := blend n r (mean M/n) 1
  have n0 : 0<n := by omega
  have nd : 0<(n:ℝ) := by exact_mod_cast n0
  have hm : 0<mean M := by unfold mean; positivity
  have h0 : 0<h := div_pos hm (by positivity)
  have hn' : (M:ℝ)<n := by exact_mod_cast hn
  have hmean : mean M<(n:ℝ) := by unfold mean; linarith
  have endp : pLine n (mean M/n) 1 h=h := by
    dsimp [pLine,h]; field_simp; ring
  obtain ⟨start,finish⟩ := interpolation_endpoints n r n0 (mean M/n) 1 h endp
  have cont : ContinuousOn g (Icc 0 h) := by
    unfold g blend pLine cdf mass
    fun_prop
  have getSign (hrn : r≤n) (q : ℝ) (hq : q∈Ioo 0 h) :
      (0<deriv g q ↔ (r:ℝ)<mean M-q) ∧ (deriv g q<0 ↔ mean M-q<r) := by
    let p := pLine n (mean M/n) 1 q
    have qh : q*(n+1:ℝ)<mean M := (lt_div_iff₀ (by positivity)).mp hq.2
    have pq : q<p := by
      dsimp [p,pLine]
      rw [one_mul,←sub_div,lt_div_iff₀ nd]; linarith
    have pp : 0<p := hq.1.trans pq
    have p1 : p<1 := by
      dsimp [p,pLine]
      rw [one_mul,←sub_div,div_lt_iff₀ nd]; linarith [hq.1]
    have mb : 0<mass n r p := by
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hrn) (pow_pos pp _))
        (pow_pos (sub_pos.mpr p1) _)
    dsimp only [g]
    rw [fixed_derivative M r n n0 hrn q pp p1]
    exact derivative_sign p q (mass n r p) n (mean M) r pq mb nd pp p1
  have left : 0∈Icc (0:ℝ) h := ⟨le_rfl,h0.le⟩
  have right : h∈Icc (0:ℝ) h := ⟨h0.le,le_rfl⟩
  have down (high : M≤3*r) (hrn : r≤n) : fixed M r (n+1)<fixed M r n := by
    have dec := strictAntiOn_of_deriv_neg (convex_Icc 0 h) cont (fun q hq => by
      rw [interior_Icc] at hq
      apply (getSign hrn q hq).2.mpr
      have : (M:ℝ)≤3*r := by exact_mod_cast high
      unfold mean; linarith [hq.1])
    have v := dec left right h0
    dsimp only [g] at v
    rw [start,finish] at v
    simpa [fixed,h] using v
  refine ⟨?_,?_,down⟩
  · intro low
    have rn : r≤n := by omega
    have inc := strictMonoOn_of_deriv_pos (convex_Icc 0 h) cont (fun q hq => by
      rw [interior_Icc] at hq
      apply (getSign rn q hq).1.mpr
      obtain ⟨small,gap⟩ := lattice_gap M r n low hn
      have iq : q<mean M/(n+1:ℝ) := hq.2
      linarith)
    have v := inc left right h0
    dsimp only [g] at v
    rw [start,finish] at v
    simpa [fixed,h] using v
  · intro high
    by_cases rn : r≤n
    · exact (down high rn).le
    · have a : n≤r := by omega
      have b : n+1≤r := by omega
      unfold fixed
      rw [cdf_at_or_after _ _ _ a,cdf_at_or_after _ _ _ b]


theorem poisson_limit (M r : ℕ) :
    Tendsto (fixed M r) atTop (𝓝 (pois M r)) := by
  -- Each term tends to e^-λ λ^i/i!; the sum has the fixed finite length r+1.
  sorry

theorem tail_exact (M r L : ℕ) (hM : 0<M) (hL : M<L) :
    (3*r<M → IsLeast (tailSet M r L) (fixed M r L) ∧ fixed M r L<pois M r) ∧
    (M≤3*r → IsGLB (tailSet M r L) (pois M r) ∧ ∀ n, L≤n → pois M r<fixed M r n) := by
  let f := fun j : ℕ => fixed M r (j+L)
  have lim : Tendsto f atTop (𝓝 (pois M r)) :=
    (poisson_limit M r).comp (tendsto_add_atTop_nat L)
  constructor
  · intro hr
    have sm : StrictMono f := strictMono_nat_of_lt_succ fun j => by
      simpa [f,Nat.succ_add] using (adjacent_order M r (j+L) hM (by omega)).1 hr
    refine ⟨⟨⟨0,by simp [f]⟩,?_⟩,?_⟩
    · rintro _ ⟨j,rfl⟩; simpa [f] using sm.monotone (Nat.zero_le j)
    · have h1 : f 1 ≤ pois M r :=
        ge_of_tendsto lim (eventually_atTop.2 ⟨1,fun j hj => sm.monotone hj⟩)
      simpa [f] using (sm (by decide : 0<1)).trans_le h1
  · intro hr
    have mono : Antitone f := antitone_nat_of_succ_le fun j => by
      simpa [f,Nat.succ_add] using (adjacent_order M r (j+L) hM (by omega)).2.1 hr
    have lower (j : ℕ) : pois M r ≤ f j :=
      le_of_tendsto lim (eventually_atTop.2 ⟨j,fun k hk => mono hk⟩)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ ⟨j,rfl⟩; exact lower j
    · intro b hb; exact ge_of_tendsto' lim (fun j => hb ⟨j,rfl⟩)
    · intro n hn
      let j := max r n
      have hj : n≤j := le_max_right _ _
      have hs := (adjacent_order M r j hM (by omega)).2.2 hr (le_max_left _ _)
      have hleft : pois M r ≤ fixed M r (j+1) := by
        simpa [f,Nat.sub_add_cancel (show L≤j+1 by omega)] using lower (j+1-L)
      have hright : fixed M r j ≤ fixed M r n := by
        simpa [f,Nat.sub_add_cancel (show L≤j by omega),Nat.sub_add_cancel hn] using
          mono (show n-L≤j-L by omega)
      exact hleft.trans_lt (hs.trans_le hright)

theorem full_after_observed (M : ℕ) (hM : 0<M) : M<firstFull M := by
  unfold firstFull; omega

theorem cap_coefficients (m δ : ℝ) (hm : 0<m) (hd : (1:ℝ)/3≤δ) (hd1 : δ<1) :
    0<m*(1-δ)/(m+δ) ∧ m*(1-δ)/(m+δ)<2/3 := by
  have den : 0<m+δ := by linarith
  refine ⟨div_pos (mul_pos hm (sub_pos.mpr hd1)) den, (div_lt_iff₀ den).mpr ?_⟩
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hd)]

theorem cap_slope (p q c A B : ℝ) (hp : p≤1/4) (hq : 0≤q) (hpq : q≤p)
    (hc : 0≤c) (hc1 : c<2/3) (hA : 0≤A) (hB : 0≤B) :
    slope p q c A B≤0 := by
  have ha : c*(1-q)-(1-p)≤0 := by nlinarith [mul_nonneg hc hq]
  have hb : c*q-p≤0 := by nlinarith [mul_nonneg (show 0≤1-c by linarith) hq]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hA) (mul_nonpos_of_nonpos_of_nonneg hb hB)

theorem capped_cell (M r : ℕ) (hM : 0<M) (hmod : M%3≠0) :
    let m := 4*M/3
    fixed M r (m+1)≤cdf m r (1/4) ∧ (r≤m → fixed M r (m+1)<cdf m r (1/4)) := by
  -- Apply general_derivative with c=m*(1-δ)/(m+δ); its interior coefficients
  -- are negative. For r≤m at least one neighboring mass is positive.
  sorry

theorem floor_dominance (M r : ℕ) (hM : 0<M) :
    tailSet M r (firstFull M) ⊆ floorSet M r ∧
    ∀ z∈floorSet M r, ∃ w∈tailSet M r (firstFull M), w≤z := by
  -- For a full cell take σ=λ/n. Compare a partial cell to the next full
  -- cell by capped_cell, and use monotonicity in σ inside each floor cell.
  sorry

theorem floor_lower_equiv (M r : ℕ) (hM : 0<M) :
    lowerBounds (floorSet M r)=lowerBounds (tailSet M r (firstFull M)) ∧
    fixed M r (firstFull M) ∈ floorSet M r := by
  obtain ⟨incl,dom⟩ := floor_dominance M r hM
  refine ⟨Set.ext fun b => ⟨fun hb z hz => hb (incl hz),?_⟩,incl ⟨0,by simp⟩⟩
  intro hb z hz
  obtain ⟨w,hw,hz'⟩ := dom z hz
  exact (hb hw).trans hz'

theorem floor_nonattainment (M r : ℕ) (hM : 0<M) (high : M≤3*r) :
    ∀ z∈floorSet M r, pois M r<z := by
  intro z hz
  obtain ⟨_,⟨j,rfl⟩,le⟩ := (floor_dominance M r hM).2 z hz
  exact ((tail_exact M r (firstFull M) hM (full_after_observed M hM)).2 high).2 _ (by omega) |>.trans_le le

theorem exact_confidences (M r : ℕ) (hM : 0<M) :
    sInf (tailSet M r (M+1))=(if 3*r<M then fixed M r (M+1) else pois M r) ∧
    sInf (floorSet M r)=(if 3*r<M then fixed M r (firstFull M) else pois M r) := by
  have H := tail_exact M r (M+1) hM (by omega)
  have F := tail_exact M r (firstFull M) hM (full_after_observed M hM)
  obtain ⟨bounds,mem⟩ := floor_lower_equiv M r hM
  have ne : (floorSet M r).Nonempty := ⟨_,mem⟩
  by_cases low : 3*r<M
  · simp only [if_pos low]
    have hb : fixed M r (firstFull M)∈lowerBounds (floorSet M r) := by
      rw [bounds]; exact (F.1 low).1.2
    exact ⟨(H.1 low).1.csInf_eq, (show IsLeast (floorSet M r) _ from ⟨mem,hb⟩).csInf_eq⟩
  · simp only [if_neg low]
    have hg := (F.2 (by omega)).1
    have hfg : IsGLB (floorSet M r) (pois M r) := by
      simpa only [IsGLB,bounds] using hg
    exact ⟨(H.2 (by omega)).1.csInf_eq (Set.range_nonempty _),hfg.csInf_eq ne⟩

theorem poisson_iff (M r : ℕ) (hM : 0<M) :
    (sInf (tailSet M r (M+1))=pois M r ↔ M≤3*r) ∧
    (sInf (floorSet M r)=pois M r ↔ M≤3*r) := by
  obtain ⟨ht,hf⟩ := exact_confidences M r hM
  rw [ht,hf]
  by_cases low : 3*r<M
  · have a := (tail_exact M r (M+1) hM (by omega)).1 low
    have b := (tail_exact M r (firstFull M) hM (full_after_observed M hM)).1 low
    simp [low,a.2.ne,b.2.ne,show ¬M≤3*r by omega]
  · simp [low,show M≤3*r by omega]

theorem rate_bounds (M r : ℕ) (hM : 0<M) :
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M*(r-mean M)*poisMass M r/(2*n)| ≤ C/(n:ℝ)^2) ∧
    (M=3*r → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M^2*poisMass M r/(12*(n:ℝ)^2)| ≤ C/(n:ℝ)^3) := by
  -- On |z|=1/2 expand the binomial generating function to second order in
  -- 1/n and extract the r-th coefficient after division by 1-z.
  sorry
end Dollo
