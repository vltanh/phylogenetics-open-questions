module

public import StarMoments.Polytope

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem normal_pair (p q : Profile n) : pair (normal p) q = score p q := by
  simp [pair,normal,score,mul_comm]

theorem normal_values {p : Profile n} (hp : p ∈ fullRows n) :
    values (normal p) = p := by
  funext S
  rw [values,normal_pair,score_endpoint hp]

theorem values_pair (c w : Profile n) : pair (values c) w = pair c (endpointSum w) := by
  simp only [pair,values,endpointSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem endpoint_inverse {q : Profile n} (h : ∀ A, ¬ Even A.card → q A = 0) :
    endpointSum (inverse q) = q := by
  funext A
  by_cases he : Even A.card
  · rw [endpoint_sum_even _ _ he,upper_inverse]
  · simp only [endpointSum,endpointProfile,ite_eq_right he,mul_zero,Finset.sum_const_zero,h A he]

theorem values_balance (c : Profile n) (A : Subsets n) (h : ¬ Even A.card) :
    pair (values c) (column A) = 0 := by
  have he : inverse (unitRow A) = column A := by
    funext S
    simp [inverse,unitRow]
  rw [values_pair,← he]
  have hz : endpointSum (inverse (unitRow A)) = 0 := by
    funext B
    by_cases hb : Even B.card
    · rw [endpoint_sum_even _ _ hb,upper_inverse]
      have hn : B ≠ A := by rintro rfl; exact h hb
      simp [unitRow,hn]
    · simp only [endpointSum,endpointProfile,ite_eq_right hb,mul_zero,
        Finset.sum_const_zero,Pi.zero_apply]
  rw [hz]
  simp [pair]

theorem values_scale {c : Profile n} (hc : properTest c) :
    ∃ p : Profile n, balanced ((oddList n).map column) p ∧
      ∃ t : ℝ, 0 < t ∧ ∀ S, values c S = t * p S := by
  obtain ⟨S,hs⟩ := hc.2
  let t := ∑ S, values c S
  have ht : 0 < t := Finset.sum_pos' (fun i _ => hc.1 i) ⟨S,Finset.mem_univ _,hs⟩
  let p := fun S => values c S / t
  refine ⟨p,⟨fun i => div_nonneg (hc.1 i) ht.le,?_,?_⟩,t,ht,?_⟩
  · unfold p
    rw [← Finset.sum_div,div_self ht.ne']
  · intro g hg
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hg
    simp only [oddList,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] at hA
    have he : pair p (column A) = pair (values c) (column A) / t := by
      simp [pair,p,div_mul_eq_mul_div,Finset.sum_div]
    rw [he,values_balance c A hA,zero_div]
  · intro i
    exact (mul_div_cancel₀ _ ht.ne').symm

theorem normal_proper {p : Profile n} (hp : p ∈ fullRows n) : properTest (normal p) := by
  have hb := ((full_rows_iff _).mp hp).1
  obtain ⟨S,hS⟩ := active_nonempty hb
  unfold properTest
  rw [normal_values hp]
  exact ⟨hb.1,S,active_mem.mp hS⟩

/-- `thm:facet` Maximal proper equality sets correspond to positive multiples of rows. -/
theorem facet_iff (c : Profile n) :
    facet c ↔ ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ S, values c S = t * p S := by
  constructor
  · intro hc
    obtain ⟨p,hp,t,ht,he⟩ := values_scale hc.1
    obtain ⟨q,hq,hs⟩ := find_elementary hp
    have hm : q ∈ fullRows n := ((rows_spec _).1 _).mpr hq
    have h0 (S) (hz : values c S = 0) : values (normal q) S = 0 := by
      rw [normal_values hm]
      apply le_antisymm _ (hq.1.1 S)
      apply le_of_not_gt
      intro h
      have hpos := active_mem.mp (hs (active_mem.mpr h))
      exact (he S).trans_gt (mul_pos ht hpos) |>.ne' <| hz
    have hz := hc.2 _ (normal_proper hm) h0
    have hs' : active p ⊆ active q := by
      intro S hS
      apply active_mem.mpr
      apply (hq.1.1 S).lt_of_ne
      intro hh
      have hh' := hz S (by rw [normal_values hm,hh])
      rw [he] at hh'
      exact (mul_pos ht (active_mem.mp hS)).ne' hh'
    have hpq := hq.2 p hp hs'
    exact ⟨p,by rwa [hpq],t,ht,he⟩
  · rintro ⟨p,hp,t,ht,he⟩
    have ha : elementary ((oddList n).map column) p := ((rows_spec _).1 _).mp hp
    obtain ⟨A,hA⟩ := active_nonempty ha.1
    refine ⟨⟨fun S => (he S).symm ▸ mul_nonneg ht.le (ha.1.1 S),A,
      (he A).symm ▸ mul_pos ht (active_mem.mp hA)⟩,?_⟩
    intro d hd hz
    obtain ⟨q,hq,u,hu,hf⟩ := values_scale hd
    have hs : active q ⊆ active p := by
      intro S hS
      apply active_mem.mpr
      apply (ha.1.1 S).lt_of_ne
      intro hh
      have hh' := hz S (by rw [he,← hh,mul_zero])
      rw [hf] at hh'
      exact (mul_pos hu (active_mem.mp hS)).ne' hh'
    have hqp := ha.2 q hq hs
    intro S h
    rw [hf,hqp] at h
    rw [he,(mul_eq_zero.mp h).resolve_left hu.ne',mul_zero]

/-- `thm:facet` Every facet test has the asserted form on normalized profiles. -/
theorem facet_form {c : Profile n} (hc : facet c) :
    ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ q : Profile n, normalized q →
      pair c q = t * score p q := by
  obtain ⟨p,hp,t,ht,he⟩ := (facet_iff _).mp hc
  refine ⟨p,hp,t,ht,?_⟩
  intro q hq
  rw [← endpoint_inverse hq.2,← values_pair,score_endpoints hp]
  simp [pair,he,mul_assoc,Finset.mul_sum]

/-- `thm:facet` Each generated row defines a facet. -/
theorem normal_facet {p : Profile n} (hp : p ∈ fullRows n) : facet (normal p) := by
  apply (facet_iff _).mpr
  exact ⟨p,hp,1,one_pos,fun S => by rw [normal_values hp,one_mul]⟩

end StarMoments
