module

public import StarMoments.Inversion
public import StarMoments.MinimalRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem completion (l : List (Subsets n)) (q : Profile n) :
    adjustable (l.map column) (inverse q) ↔
      ∃ z : Profile n, (∀ A, A ∉ l → z A = q A) ∧ ∀ S, 0 ≤ inverse z S := by
  induction l generalizing q with
  | nil =>
    constructor
    · exact fun h => ⟨q,fun _ _ => rfl,h⟩
    · rintro ⟨z,h,hz⟩
      have he : z = q := funext (fun A => h A List.not_mem_nil)
      exact he ▸ hz
  | cons A l ih =>
    rw [List.map_cons,adjustable]
    constructor
    · rintro ⟨t,ht⟩
      rw [← inverse_add_column] at ht
      obtain ⟨z,hz,h⟩ := (ih _).mp ht
      refine ⟨z,?_,h⟩
      intro B hB
      simp only [List.mem_cons,not_or] at hB
      simpa [unitRow,hB.1] using hz B hB.2
    · rintro ⟨z,hz,h⟩
      refine ⟨z A - q A,?_⟩
      rw [← inverse_add_column,ih]
      refine ⟨z,?_,h⟩
      intro B hB
      by_cases he : B = A
      · simp [he,unitRow]
      · simp [hz B (by simp [he,hB]),unitRow,he]

theorem endpoint_sum_normalized (w : Profile n) (hw : ∑ S, w S = 1) :
    normalized (endpointSum w) := by
  constructor
  · simpa [endpointSum,endpointProfile] using hw
  · intro A h
    simp [endpointSum,endpointProfile,h]

theorem endpoint_sum_even (w : Profile n) (A : Subsets n) (ha : Even A.card) :
    endpointSum w A = upper w A := by
  simp [endpointSum,endpointProfile,upper,contains,ha]

theorem star_weights (q : Profile n) :
    InStar n q ↔ ∃ w : Profile n, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧ q = endpointSum w := by
  constructor
  · rintro ⟨w0,s,v,h0,hv,ht,hq⟩
    let w := fun S => w0 * unitRow ∅ S + if S ∈ s then v S else 0
    refine ⟨w,?_,?_,?_⟩
    · intro S
      apply add_nonneg
      · exact mul_nonneg h0 (by unfold unitRow; split <;> norm_num)
      · split
        · exact hv _ ‹_›
        · exact le_rfl
    · simpa [w,unitRow,Finset.sum_add_distrib,← Finset.sum_filter] using ht
    · funext A
      rw [hq]
      have he : endpointProfile ∅ A = if A = ∅ then 1 else 0 := by
        by_cases h : A = ∅ <;> simp [endpointProfile,h]
      simp [endpointSum,w,add_mul,Finset.sum_add_distrib,unitRow,ite_mul,he]
  · rintro ⟨w,hw,ht,rfl⟩
    exact ⟨0,Finset.univ,w,le_rfl,fun S _ => hw S,by simpa using ht,by simp [endpointSum]⟩

/-- `lem:inversion` Odd-coordinate completion characterizes the hull. -/
theorem star_completion (q : Profile n) :
    InStar n q ↔ normalized q ∧ adjustable ((oddList n).map column) (inverse q) := by
  rw [star_weights,completion]
  constructor
  · rintro ⟨w,hw,ht,rfl⟩
    refine ⟨endpoint_sum_normalized w ht,upper w,?_,by rw [inverse_upper]; exact hw⟩
    intro A hA
    simp [oddList] at hA
    exact (endpoint_sum_even w A hA).symm
  · rintro ⟨hn,z,hz,hw⟩
    have ht : (∑ S, inverse z S) = 1 := by
      have h := congrFun (upper_inverse z) ∅
      rw [hz ∅ (by simp [oddList]),hn.1] at h
      simpa [upper,contains] using h
    refine ⟨inverse z,hw,ht,?_⟩
    funext A
    by_cases h : Even A.card
    · rw [endpoint_sum_even _ _ h,upper_inverse,hz _ (by simp [oddList,h])]
    · rw [hn.2 A h,(endpoint_sum_normalized _ ht).2 A h]

theorem score_inverse (p q : Profile n) : score p q = pair p (inverse q) := by
  unfold score pair inverse
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- `thm:full` Halfspaces characterize all endpoint profiles. -/
theorem full_iff_halfspaces (q : Profile n) :
    InStar n q ↔ fullHalfspaces q := by
  rw [star_completion,← (rows_spec _).2]
  simp only [fullHalfspaces,fullRows,score_inverse,passes]

/-- `thm:full` Final rows have precisely the minimal balanced supports. -/
theorem full_rows_iff (p : Profile n) :
    p ∈ fullRows n ↔ balanced ((oddList n).map column) p ∧
      ∀ q, balanced ((oddList n).map column) q → ¬active q ⊂ active p := by
  rw [fullRows,(rows_spec _).1]
  constructor
  · rintro ⟨hp,hmin⟩
    refine ⟨hp,fun q hq hss => ?_⟩
    exact hss.2 (hmin q hq hss.1 ▸ Finset.Subset.refl _)
  · rintro ⟨hp,hmin⟩
    refine ⟨hp,?_⟩
    intro q hq hs
    by_contra hn
    obtain ⟨_,_,_,r,hr,hss,_⟩ := cut_row hp hq hs hn
    exact hmin r hr hss

/-- `thm:full` Odd sets impose parity balance on the row weights. -/
theorem balanced_odd (p : Profile n) :
    balanced ((oddList n).map column) p ↔ (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      ∀ A : Subsets n, ¬ Even A.card → (∑ S ∈ A.powerset, phase S * p S) = 0 := by
  have hpair (A : Subsets n) :
      pair p (column A) = (∑ S ∈ A.powerset, phase S * p S) * phase A := by
    have hset : Finset.univ.filter (fun S => S ⊆ A) = A.powerset := by ext; simp
    rw [← hset,Finset.sum_filter,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    unfold column contains
    split <;> ring
  unfold balanced
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro h A hA
    have ht := h _ (List.mem_map.mpr ⟨A,by simpa only [oddList,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using hA,rfl⟩)
    rw [hpair] at ht
    exact (mul_eq_zero.mp ht).resolve_right (by unfold phase; exact pow_ne_zero _ (by norm_num))
  · intro h g hg
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hg
    simp only [oddList,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] at hA
    rw [hpair,h A hA,zero_mul]

/-- `thm:full` A test reads its own weights on signed endpoint sums. -/
theorem score_endpoints {p : Profile n} (hp : p ∈ fullRows n) (w : Profile n) :
    score p (endpointSum w) = pair p w := by
  have he : score p (endpointSum w) = score p (upper w) := by
    apply Finset.sum_congr rfl
    intro A _
    by_cases h : Even A.card
    · rw [endpoint_sum_even w A h]
    · have hm : A ∈ oddList n := by
        simpa only [oddList,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and] using h
      have hz := ((full_rows_iff p).mp hp).1.2.2 _ (List.mem_map.mpr ⟨A,hm,rfl⟩)
      rw [hz,mul_zero,mul_zero]
  rw [he,score_inverse,inverse_upper]

theorem score_endpoint {p : Profile n} (hp : p ∈ fullRows n) (S : Subsets n) :
    score p (endpointProfile S) = p S := by
  have he : endpointSum (unitRow S) = endpointProfile S := by
    funext A
    simp [endpointSum,unitRow]
  simpa [he,unitRow,pair] using score_endpoints hp (unitRow S)

end StarMoments
