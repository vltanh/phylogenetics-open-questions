module

public import StarMoments.ThroughRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem common_mass (hn : 3 ≤ n) :
    ∃ u : ↥(fullRows n) → Profile n, ∃ ε : ℝ, 0 < ε ∧
      ∀ p : ↥(fullRows n), (∑ S, u p S) = 1 ∧ pair p.val (u p) = -ε ∧
        (∀ r ∈ fullRows n, r ≠ p.val → ε ≤ pair r (u p)) ∧
        (p.val ∈ positiveRows n → ∀ z, 0 < ∑ S, u p S * starTable (endpoint S) z) := by
  choose w hw using fun p : ↥(fullRows n) => separating_weights hn p.property
  let t (p : ↥(fullRows n)) := ∑ S, w p S
  let M := (∑ p, t p) + 1
  have hpos (p) : 0 < t p := (hw p).1
  have hm : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun p _ => (hpos p).le)) one_pos
  let d (p : ↥(fullRows n)) := (M - t p) / ∑ S, outside p.val S
  have ho (p : ↥(fullRows n)) : 0 < ∑ S, outside p.val S :=
    one_pos.trans_le (escape_data hn p.property).1
  have hd (p) : 0 ≤ d p := by
    have hle : t p ≤ ∑ p, t p :=
      Finset.single_le_sum (f:=t) (fun i _ => (hpos i).le) (Finset.mem_univ p)
    exact div_nonneg (sub_nonneg.mpr (hle.trans (lt_add_one _).le)) (ho p).le
  let u (p : ↥(fullRows n)) (S) := (w p S + d p * outside p.val S) / M
  have hsum (p : ↥(fullRows n)) (r : Profile n) : pair r (u p) =
      (pair r (w p) + d p * pair r (outside p.val))/M := by
    simp only [pair,u,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm]
  have hplus (p : ↥(fullRows n)) (S) : 0 ≤ outside p.val S := by
    unfold outside; split <;> norm_num
  refine ⟨u,1/M,by positivity,fun p => ⟨?_,?_,?_,?_⟩⟩
  · simp only [u,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,d,
      div_mul_cancel₀ _ (ho p).ne']
    change (t p + (M - t p))/M = 1
    rw [add_sub_cancel,div_self hm.ne']
  · rw [hsum, pair_outside ((full_rows_iff _).mp p.property).1,(hw p).2.1]
    ring
  · intro r hr hne
    rw [hsum]
    apply div_le_div_of_nonneg_right _ hm.le
    exact ((hw p).2.2.1 r hr hne).trans (le_add_of_nonneg_right (mul_nonneg (hd p)
      (Finset.sum_nonneg (fun S _ => mul_nonneg (((full_rows_iff _).mp hr).1.1 S) (hplus p S)))))
  · intro hr z
    simp only [u,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
    apply div_pos _ hm
    exact add_pos_of_pos_of_nonneg ((hw p).2.2.2 (Finset.mem_filter.mp hr).2 z)
      (Finset.sum_nonneg (fun S _ => mul_nonneg (mul_nonneg (hd p) (hplus p S))
        ((site_law (endpoint_parameter S)).1 z)))
/-- `thm:midpoint` Each facet has a violating profile such that every pairwise midpoint belongs to the model. The retained rows have positive site witnesses. -/
theorem common_profiles (hn : 3 ≤ n) :
    ∃ u : ↥(fullRows n) → Profile n,
      (∀ p, normalized (endpointSum (u p)) ∧ ¬ InStar n (endpointSum (u p))) ∧
      (∀ p q, p ≠ q → InStar n (meanProfile (endpointSum (u p)) (endpointSum (u q)))) ∧
      ∀ p : ↥(fullRows n), p.val ∈ positiveRows n →
        ∀ z, 0 < ∑ S, u p S * starTable (endpoint S) z := by
  obtain ⟨u,ε,he,hu⟩ := common_mass hn
  have normed (p) := endpoint_sum_normalized (u p) (hu p).1
  refine ⟨u,?_,?_,fun p => (hu p).2.2.2⟩
  · intro p
    refine ⟨normed p,fun h => ?_⟩
    have ht := ((full_iff_halfspaces _).mp h).2 _ p.property
    rw [score_endpoints p.property,(hu p).2.1] at ht
    linarith
  intro p q hpq
  apply (full_iff_halfspaces _).mpr
  have hnq : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  refine ⟨?_,?_⟩
  · constructor
    · simp only [meanProfile,(normed p).1,(normed q).1]
      norm_num
    intro A hA
    simp [meanProfile,(normed p).2 A hA,(normed q).2 A hA]
  intro r hr
  rw [score_mean,score_endpoints hr,score_endpoints hr]
  apply div_nonneg _ (by norm_num)
  by_cases hrp : r = p.val
  · rw [hrp,(hu p).2.1]
    linarith [(hu q).2.2.1 p.val p.property hnq]
  have hh := (hu p).2.2.1 r hr hrp
  by_cases hrq : r = q.val
  · rw [hrq] at hh ⊢
    rw [(hu q).2.1]
    linarith
  linarith [(hu q).2.2.1 r hr hrq]

/-- `thm:midpoint` Tests with midpoint-closed rejection sets on normalized profiles need at least the facet count. -/
theorem midpoint_profiles {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    (fullRows n).card ≤ Fintype.card T := by
  obtain ⟨u,hbad,hgood,_⟩ := common_profiles hn
  have hs (p) : ∃ j, ¬ P j (endpointSum (u p)) := by
    by_contra! hall
    exact (hbad p).2 ((hdesc _ (hbad p).1).mpr hall)
  choose code hc using hs
  have hi : Function.Injective code := by
    intro p q he
    by_contra hpq
    have h := hgood p q hpq
    exact hconv (code p) _ _ (hc p) (he.symm ▸ hc q)
      ((hdesc _ ((full_iff_halfspaces _).mp h).1).mp h _)
  simpa using Fintype.card_le_of_injective code hi

/-- `thm:midpoint` Tests with midpoint-closed rejection sets on positive symmetric laws need at least the retained row count. -/
theorem midpoint_positive {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Table n → Prop)
    (hdesc : ∀ t, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, P j t))
    (hconv : ∀ j t v, ¬ P j t → ¬ P j v → ¬ P j (fun z => (t z + v z)/2)) :
    (positiveRows n).card ≤ Fintype.card T := by
  obtain ⟨u,hbad,hgood,hpos⟩ := common_profiles hn
  let f (p : ↥(positiveRows n)) : ↥(fullRows n) :=
    ⟨p.val,(Finset.mem_filter.mp p.property).1⟩
  let t (p : ↥(positiveRows n)) (z) := ∑ S, u (f p) S * starTable (endpoint S) z
  have ht (p) (z) : 0 < t p z := hpos (f p) p.property z
  have hf (p) : fourier (t p) = endpointSum (u (f p)) := by
    funext A
    unfold t
    rw [mixture_fourier]
    simp only [endpoint_transform,endpointSum]
  have hs (p) : ∃ j, ¬ P j (t p) := by
    by_contra! hall
    have h := (hdesc (t p) (ht p) (by rw [hf]; exact (hbad (f p)).1)).mpr hall
    rw [closed_iff_star,hf] at h
    exact (hbad (f p)).2 h
  choose code hc using hs
  have hi : Function.Injective code := by
    intro p q he
    by_contra hpq
    have hne : f p ≠ f q := fun h => hpq (Subtype.ext (congrArg (fun r : ↥(fullRows n) => r.val) h))
    let w := fun z => (t p z + t q z) / 2
    have hw (z) : 0 < w z := div_pos (add_pos (ht p z) (ht q z)) (by norm_num)
    have heq : fourier w = meanProfile (endpointSum (u (f p))) (endpointSum (u (f q))) := by
      funext A
      unfold w
      rw [fourier_div,fourier_add,hf,hf]
      rfl
    have h : closedCFN w := by rw [closed_iff_star,heq]; exact hgood _ _ hne
    exact hconv (code p) _ _ (hc p) (he.symm ▸ hc q)
      ((hdesc w hw ((closed_iff_halfspaces _).mp h).1).mp h _)
  simpa using Fintype.card_le_of_injective code hi

end StarMoments
