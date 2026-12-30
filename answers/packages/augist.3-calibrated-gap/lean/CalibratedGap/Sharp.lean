module

public import CalibratedGap.Reporting

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {G : Type} [Fintype G]

lemma chooseCutoff (Q Y : G → ℝ) (hQ : Law Q) {t : ℝ} (h : average Q Y < t) :
    ∃ k, Y k < t ∧ massFrom Q Y t (Y k) ≤ 0 ∧ 0 ≤ massAbove Q Y t (Y k) := by
  have he : ∑ g, Q g * (Y g - t) < 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hQ.2,one_mul]
    exact sub_neg.mpr h
  have hn : (univ : Finset G).Nonempty := by
    by_contra! hn
    rw [hn,sum_empty] at he
    exact (lt_irrefl _ he)
  obtain ⟨u,_,hu⟩ := exists_min_image univ Y hn
  have hu' (g) : Y u ≤ Y g := hu g (mem_univ g)
  have hut : Y u < t := by
    by_contra! hle
    exact he.not_ge (sum_nonneg fun g _ =>
      mul_nonneg (hQ.1 _) (sub_nonneg.mpr (hle.trans (hu' g))))
  let S := univ.filter fun k => Y k < t ∧ massFrom Q Y t (Y k) ≤ 0
  have hS : u ∈ S := mem_filter.mpr
    ⟨mem_univ _,hut, by simpa only [massFrom,ite_eq_left (hu' _)] using he.le⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image S Y ⟨_,hS⟩
  refine ⟨k,(mem_filter.mp hk).2.1,(mem_filter.mp hk).2.2,?_⟩
  let A := univ.filter fun v => Y k < Y v
  by_cases ha : A.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image A Y ha
    have hjk := (mem_filter.mp hj).2
    have heq : massAbove Q Y t (Y k) = massFrom Q Y t (Y j) := by
      apply sum_congr rfl
      intro i _
      have hi : Y k < Y i ↔ Y j ≤ Y i :=
        ⟨fun hki => hmin i (mem_filter.mpr ⟨mem_univ _,hki⟩),hjk.trans_le⟩
      simp only [hi]
    rw [heq]
    by_cases hjt : Y j < t
    · by_contra! hc
      exact hjk.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,hjt,hc.le⟩))
    · apply sum_nonneg
      intro g _
      split
      next hg =>
        exact mul_nonneg (hQ.1 _) (sub_nonneg.mpr ((not_lt.mp hjt).trans hg))
      next => exact le_rfl
  · apply sum_nonneg
    intro g _
    have hg : ¬ Y k < Y g := fun he => ha ⟨g,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    simp only [ite_eq_right hg,le_refl]

lemma blend {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    ∃ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 ∧ (1-r) * a + r * b = 0 := by
  rcases ha.eq_or_lt with ha|ha
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [←ha]⟩
  have hd : 0 < a-b := by linarith
  refine ⟨a/(a-b), ⟨by positivity,(div_le_one hd).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

lemma saturate (Q Y : G → ℝ) (hQ : Law Q) {t : ℝ} (h : average Q Y < t) :
    ∃ k, Y k < t ∧ ∃ u : G → ℝ, (∀ g, u g ∈ Set.Icc (0:ℝ) (Q g)) ∧
      average u Y = (∑ g, u g) * t ∧ (∑ g, u g) = stopLoss Q Y (Y k) / (t-Y k) := by
  obtain ⟨k,hk,h1,h2⟩ := chooseCutoff _ _ hQ h
  obtain ⟨r,hr,hb⟩ := blend h2 h1
  let u (g : G) := if Y k < Y g then Q g else if Y k = Y g then r * Q g else 0
  have hu (g) : u g ∈ Set.Icc (0:ℝ) (Q g) := by
    unfold u
    split
    · exact ⟨hQ.1 _,le_rfl⟩
    · split
      · exact ⟨mul_nonneg hr.1 (hQ.1 g),mul_le_of_le_one_left (hQ.1 g) hr.2⟩
      · exact ⟨le_rfl,hQ.1 _⟩
  have hm : average u Y = (∑ g, u g) * t := by
    rw [← sub_eq_zero]
    apply Eq.trans _ hb
    unfold massAbove massFrom average
    rw [sum_mul,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    rcases lt_trichotomy (Y k) (Y g) with hg|hg|hg
    · simp only [u,ite_eq_left hg,ite_eq_left hg.le]
      ring
    · simp only [u,ite_eq_right (lt_irrefl _),hg,le_refl,↓reduceIte]
      ring
    · simp only [u,ite_eq_right hg.not_gt,ite_eq_right hg.ne',
        ite_eq_right hg.not_ge,zero_mul,mul_zero,sub_self,add_zero]
  refine ⟨k,hk,u,hu,hm,?_⟩
  rw [eq_div_iff (sub_pos.mpr hk).ne',mul_sub,← hm]
  unfold average stopLoss
  unfold average
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rcases lt_trichotomy (Y k) (Y g) with hg|hg|hg
  · dsimp only
    rw [max_eq_left (sub_nonneg.mpr hg.le), ← mul_sub]
    simp [u,hg]
  · simp [hg]
  · simp [u, hg.not_gt,hg.ne',max_eq_right (sub_nonpos.mpr hg.le)]

lemma normalize (Q u : G → ℝ) (hQ : Law Q) (hu : ∀ g, 0 ≤ u g) :
    Law (scaled Q u) ∧ ∀ g, (∑ i, u i) * scaled Q u g = u g := by
  by_cases h : ∑ i, u i = 0
  · have he := (sum_eq_zero_iff_of_nonneg (fun g _ => hu g)).mp h
    have e : scaled Q u = Q := by ext; simp [scaled,h]
    rw [e]
    exact ⟨hQ,fun g => by rw [h,zero_mul,he g (mem_univ _)]⟩
  · have hn : 0 ≤ ∑ i, u i := sum_nonneg (fun g _ => hu g)
    unfold Law
    simp only [scaled,ite_eq_right h]
    exact ⟨⟨fun g => div_nonneg (hu g) hn,by rw [← sum_div,div_self h]⟩,
      fun g => by field_simp⟩

lemma realize (Q Y u : G → ℝ) (hQ : Law Q) (hu : ∀ g, u g ∈ Set.Icc 0 (Q g))
    (t : ℝ) (hm : average u Y = (∑ g, u g) * t) :
    Law (binaryMass u) ∧ (∀ w, Law (binaryReport Q u w)) ∧
    marginal (binaryMass u) (binaryReport Q u) = Q ∧
    (∑ g, u g) ≤ tail (binaryMass u) (report (binaryReport Q u) Y) t := by
  have hn := normalize Q u hQ (fun g => (hu g).1)
  have hn' := normalize Q (Q-u) hQ (fun g => sub_nonneg.mpr (hu g).2)
  have hc : 1 - ∑ g, u g = ∑ g, (Q-u) g := by simp [sum_sub_distrib,hQ.2]
  have hz : 0 ≤ ∑ g, u g := sum_nonneg (fun g _ => (hu g).1)
  have hq : 0 ≤ 1 - ∑ g, u g := by
    rw [hc]
    exact sum_nonneg fun g _ => sub_nonneg.mpr (hu g).2
  have hw : Law (binaryMass u) := by
    exact ⟨fun b => by cases b; exact hq; exact hz, by simp [binaryMass]⟩
  refine ⟨hw,fun w => by cases w; exact hn'.1; exact hn.1,?_,?_⟩
  · funext g
    simp only [marginal,Fintype.sum_bool,binaryMass,binaryReport,Bool.false_eq_true,↓reduceIte,hn.2]
    rw [hc,hn'.2]
    simp
  · unfold tail
    rw [Fintype.sum_bool]
    apply le_add_of_le_of_nonneg
    · split
      next => exact le_rfl
      next he =>
        rcases hz.eq_or_lt with hh|hh
        · exact hh.symm.le
        · have hh' : report (binaryReport Q u) Y true = t := by
            apply mul_left_cancel₀ hh.ne'
            simp only [binaryReport,report,average,↓reduceIte,mul_sum,← mul_assoc,hn.2]
            exact hm
          exact False.elim (he hh'.ge)
    · split <;> first | exact le_rfl | exact hw.1 _

/-- `thm:sharp` For a fixed marginal the cutoff envelope is attained by a binary report with unrestricted conditional laws. -/
theorem sharpTail (Q Y : G → ℝ) (hQ : Law Q) (t : ℝ) :
    ∃ (μ : Bool → ℝ) (R : Bool → G → ℝ),
      Law μ ∧ (∀ w, Law (R w)) ∧ marginal μ R = Q ∧
      (tail μ (report R Y) t = 1 ∨
        ∃ k, Y k < t ∧ tail μ (report R Y) t = stopLoss Q Y (Y k) / (t-Y k)) := by
  by_cases h : average Q Y < t
  · obtain ⟨k,hk,u,hu,hm,he⟩ := saturate _ _ hQ h
    obtain ⟨h1,h2,h3,h4⟩ := realize _ _ u hQ hu t hm
    refine ⟨_,_,h1,h2,h3,Or.inr ⟨k,hk,le_antisymm ?_ (he.symm.le.trans h4)⟩⟩
    simpa only [h3] using reportTail _ _ Y h1 h2 hk
  · let μ := uniform Bool
    have hμ : Law μ := lawUniform (by simp)
    refine ⟨μ,fun _ => Q,hμ,fun _ => hQ,?_,Or.inl ?_⟩
    · funext g
      simp only [marginal,← sum_mul,hμ.2,one_mul]
    · have he : t ≤ average Q Y := not_lt.mp h
      apply Eq.trans _ hμ.2
      apply sum_congr rfl
      intro w _
      exact ite_eq_left he

end CalibratedGap
