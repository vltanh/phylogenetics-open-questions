module

public import RateMoment.Local

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open Filter Topology

variable {ι : Type} [Fintype ι]

def padded (p : ι → ℝ) (e : ℝ) : Option ι → ℝ
  | none => 1 - e * ∑ i, p i
  | some i => e * p i

def added (r : ι → ℝ) (a : ℝ) : Option ι → ℝ
  | none => a
  | some i => r i

def filler (p r : ι → ℝ) (e : ℝ) : ℝ :=
  (1 - e * moment p r 1) / (1 - e * ∑ i, p i)

theorem padded_average (p r : ι → ℝ) (e a : ℝ) (h : ℝ → ℝ) :
    average (padded p e) (added r a) h =
      (1 - e * ∑ i, p i) * h a + e * average p r h := by
  simp [average, Fintype.sum_option, padded, added, mul_assoc, Finset.mul_sum]

theorem padded_supported (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 < r i)
    {e a : ℝ} (he : 0 < e) (ha : 0 < a) (ht : 0 < 1 - e * ∑ i, p i) :
    supported (padded p e) (added r a) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_ | i)
    · exact ht.le
    · exact mul_nonneg he.le (hp i)
  · simp [padded, Fintype.sum_option, ← Finset.mul_sum]
  · rintro (_ | i) _
    · exact ha
    · exact hr i

theorem padded_bound (p q r : ι → ℝ) {M : ℝ} (hM : 1 < M) :
    ∃ e : ℝ, 0 < e ∧ 0 < 1 - e * ∑ i, p i ∧ 0 < filler p r e ∧
      moment (padded p e) (added r (filler p r e)) 2 < M ∧
      moment (padded q e) (added r (filler p r e)) 2 < M := by
  have hfill : ContinuousAt (filler p r) 0 := by
    unfold filler
    fun_prop (disch := simp)
  have hsmall (s : ι → ℝ) :
      ∀ᶠ e in 𝓝 (0 : ℝ), moment (padded s e) (added r (filler p r e)) 2 < M := by
    apply ContinuousAt.eventually_lt _ continuousAt_const
    · simpa [moment, padded_average, filler] using hM
    · simp only [moment, padded_average]
      fun_prop
  have hwt : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < 1 - e * ∑ i, p i := by
    apply ContinuousAt.eventually_lt continuousAt_const
    · fun_prop
    · simp
  have ha := continuousAt_const.eventually_lt hfill (by simp [filler] : 0 < filler p r 0)
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (hwt.and (ha.and ((hsmall p).and (hsmall q))))
  refine ⟨δ/2, by linarith, hnear ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem padded_mean (p r : ι → ℝ) {e : ℝ} (ht : 0 < 1 - e * ∑ i, p i) :
    moment (padded p e) (added r (filler p r e)) 1 = 1 := by
  simp only [moment,padded_average,pow_one,filler]
  rw [mul_div_cancel₀ _ ht.ne',sub_add_cancel]

def annihilates (d : ℕ) (h : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (w r : ι → ℝ) (u : ℝ), 2 < u → (∀ i, 0 < r i) →
    (∀ k ≤ d, moment w r k = 0) → (∀ j, laplace w r (nodes u j) = 0) →
    average w r h = 0

theorem annihilates_of_equal_test (d : ℕ) {M : ℝ} (hM : 1 < M) (h : ℝ → ℝ)
    (htest : ∀ {ι : Type} [Fintype ι] (w v r : ι → ℝ) (u : ℝ), (∀ i, 0 < r i) →
      supported w r → supported v r → moment w r 2 < M → moment v r 2 < M →
      (1 ≤ d → moment w r 1 = 1 ∧ moment v r 1 = 1) → 2 < u →
      sameMoments d w r v r → tripod w r u = tripod v r u →
      average w r h = average v r h) :
    annihilates d h := by
  intro ι _ w r u hu hr hm hn
  let q := fun i => |w i|
  let p := fun i => q i + w i
  have hp (i : ι) : 0 ≤ p i := neg_le_iff_add_nonneg.mp (neg_le_abs _)
  have heq : (∑ i, p i) = ∑ i, q i := by
    have h0 : ∑ i, w i = 0 := by simpa [moment,average] using hm 0 (by omega)
    simp [p,Finset.sum_add_distrib,h0]
  obtain ⟨e,he,ht,ha,hp2,hq2⟩ := padded_bound p q r hM
  let a := filler p r e
  let s := added r a
  have hs : ∀ i, 0 < s i := by
    rintro (_ | i)
    · exact ha
    · exact hr i
  have hw := padded_supported p r hp hr he ha ht
  have hv := padded_supported q r (fun i => abs_nonneg _) hr he ha (by rwa [← heq])
  have split (f : ℝ → ℝ) : average p r f = average q r f + average w r f := by
    simp [p,average,add_mul,Finset.sum_add_distrib]
  have hdiff (f : ℝ → ℝ) (hf : average w r f = 0) :
      average (padded p e) s f = average (padded q e) s f := by
    unfold s
    rw [padded_average,padded_average,heq,split,hf,add_zero]
  have hd : sameMoments d (padded p e) s (padded q e) s :=
    fun k hk => hdiff _ (hm k hk)
  have hc := htest _ _ s u hs hw hv hp2 hq2
    (fun hk => ⟨padded_mean _ _ ht, (hd _ hk).symm.trans (padded_mean _ _ ht)⟩) hu hd
    ((tripod_iff _ _ _ _ _ _ hw.2.1 hv.2.1).mpr (fun j => hdiff _ (hn j)))
  unfold s at hc
  rw [padded_average,padded_average,heq,split] at hc
  exact add_left_cancel (show average q r h + average w r h = average q r h + 0 by
    rw [add_zero]
    exact mul_left_cancel₀ he.ne' (add_left_cancel hc))

theorem identified_annihilates {d : ℕ} {h : ℝ → ℝ} (hh : identified d h) :
    annihilates d h := by
  apply annihilates_of_equal_test d (by norm_num : (1:ℝ) < 2)
  intro ι _ w v r u _ hw hv _ _ _ hu hd hf
  exact hh w r v r u u hw hv hu hu hd hf

theorem capped_annihilates {d : ℕ} {M : ℝ} {h : ℝ → ℝ} (hd : 1 ≤ d)
    (hM : 1 < M) (hh : identifiedCapped d M h) : annihilates d h := by
  apply annihilates_of_equal_test d hM
  intro ι _ w v r u hr hw hv hw2 hv2 hmean hu hm hf
  let μ : RateLaw ι := ⟨w,r,hw.1,fun i => (hr i).le,hw.2.1,
    by simpa [moment,average] using (hmean hd).1⟩
  let ν : RateLaw ι := ⟨v,r,hv.1,fun i => (hr i).le,hv.2.1,
    by simpa [moment,average] using (hmean hd).2⟩
  exact hh μ ν u u hw.2.2 hv.2.2 hw2.le hv2.le hu hu hm hf

end RateMoment
