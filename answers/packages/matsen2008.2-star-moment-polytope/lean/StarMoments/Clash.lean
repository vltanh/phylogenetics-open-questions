module

public import StarMoments.PatternDefs
public import StarMoments.Polytope

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)

theorem total_count : total k m = k + (k : ℝ) * m := by
  simp [total,Index,Fintype.card_sum,Fintype.card_prod]

theorem total_pos (hk : 0 < k) (hm : 0 < m) : 0 < total k m - 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [total_count]
  nlinarith

theorem edge_card (e : Index k m) : (edges f a e).card = 2 := by
  rcases e with i | ⟨i,j⟩ <;> simp [edges,matching,spoke]

theorem edge_left {i i' : Fin k} {b b' : Bool} (h : i ≠ i') (e : Index k m) :
    ¬ {f (.inl (i,b)),f (.inl (i',b'))} ⊆ edges f a e := by
  rcases e with x | ⟨x,y⟩ <;> simp [Finset.insert_subset_iff,edges,matching,spoke] <;> grind

theorem edge_right {j j' : Fin m} (h : j ≠ j') (e : Index k m) :
    ¬ {f (.inr j),f (.inr j')} ⊆ edges f a e := by
  rcases e with x | ⟨x,y⟩ <;> simp [Finset.insert_subset_iff,edges,matching,spoke]; grind

theorem edge_opposite (i : Fin k) (j : Fin m) (e : Index k m) :
    ¬ {f (.inl (i,!(a i j))),f (.inr j)} ⊆ edges f a e := by
  rcases e with x | ⟨x,y⟩ <;> simp [Finset.insert_subset_iff,edges,matching,spoke]; grind

theorem edge_clash (e d : Index k m) (h : e ≠ d) :
    ∃ A : Subsets n, A.card = 2 ∧ A ⊆ edges f a e ∪ edges f a d ∧
      ∀ g, ¬ A ⊆ edges f a g := by
  rcases e with i | ⟨i,j⟩ <;> rcases d with r | ⟨r,s⟩
  · have hi : i ≠ r := by simpa using h
    refine ⟨{f (.inl (i,false)),f (.inl (r,false))},?_,?_,edge_left f a hi⟩
    · simp [hi]
    · simp [Finset.insert_subset_iff,edges,matching]
  · by_cases hi : i = r
    · subst r
      refine ⟨{f (.inl (i,!(a i s))),f (.inr s)},?_,?_,edge_opposite f a i s⟩
      · simp
      · cases hb : a i s <;> simp [Finset.insert_subset_iff,edges,matching,spoke,hb]
    · refine ⟨{f (.inl (i,false)),f (.inl (r,a r s))},?_,?_,edge_left f a hi⟩
      · simp [hi]
      · simp [Finset.insert_subset_iff,edges,matching,spoke]
  · by_cases hi : i = r
    · subst r
      refine ⟨{f (.inl (i,!(a i j))),f (.inr j)},?_,?_,edge_opposite f a i j⟩
      · simp
      · cases hb : a i j <;> simp [Finset.insert_subset_iff,edges,matching,spoke,hb]
    · refine ⟨{f (.inl (i,a i j)),f (.inl (r,false))},?_,?_,edge_left f a hi⟩
      · simp [hi]
      · simp [Finset.insert_subset_iff,edges,matching,spoke]
  · by_cases hi : i = r
    · subst r
      have hj : j ≠ s := by simpa using h
      refine ⟨{f (.inr j),f (.inr s)},?_,?_,edge_right f a hj⟩
      · simp [hj]
      · simp [Finset.insert_subset_iff,edges,spoke]
    · refine ⟨{f (.inl (i,a i j)),f (.inl (r,a r s))},?_,?_,edge_left f a hi⟩
      · simp [hi]
      · simp [Finset.insert_subset_iff,edges,spoke]

/-- `lem:packing` The graph profiles have unit mass and zero odd coordinates. -/
theorem outside_normalized (hk : 0 < k) (hm : 0 < m) :
    normalized (outsidePoint f a) := by
  constructor
  · have hp := total_pos hk hm
    rw [total_count] at hp
    simp [outsidePoint,endpointProfile,total_count,hp.ne']
  · intro A h
    simp only [outsidePoint,endpointProfile,ite_eq_right h,Finset.sum_const_zero,sub_zero,zero_div]

theorem outside_zero (A : Subsets n) (hc : A.card = 2) (hz : ∀ e, ¬ A ⊆ edges f a e) :
    outsidePoint f a A = 0 := by
  have hn : A ≠ ∅ := by rintro rfl; simp at hc
  simp [outsidePoint,endpointProfile,hn,hz]

theorem edge_budget (w : Profile n) (hw : ∀ S, 0 ≤ w S) (ht : ∑ S, w S = 1)
    (h : outsidePoint f a = endpointSum w) :
    (∑ e, endpointSum w (edges f a e)) ≤ 1 := by
  have hh (S : Subsets n) (hp : 0 < w S) (e d : Index k m)
      (he : edges f a e ⊆ S) (hd : edges f a d ⊆ S) : e = d := by
    by_contra hn
    obtain ⟨A,hc,hs,hz⟩ := edge_clash f a e d hn
    have hA := Finset.Subset.trans hs (Finset.union_subset he hd)
    have hzero := outside_zero f a A hc hz
    rw [h] at hzero
    have hpos : 0 < endpointSum w A := by
      apply Finset.sum_pos'
      · intro B _
        exact mul_nonneg (hw B) (by unfold endpointProfile; split_ifs <;> norm_num)
      · exact ⟨S,Finset.mem_univ _,by simpa [endpointProfile,hA,hc] using hp⟩
    exact hpos.ne' hzero
  unfold endpointSum
  rw [Finset.sum_comm,← ht]
  apply Finset.sum_le_sum
  intro S _
  rcases (hw S).eq_or_lt with h0 | hp
  · simp [← h0]
  by_cases he : ∃ e, edges f a e ⊆ S
  · obtain ⟨e,he⟩ := he
    rw [Fintype.sum_eq_single e]
    · simp [endpointProfile,he,edge_card]
    · intro d hn
      have hd : ¬ edges f a d ⊆ S := fun hd => hn (hh S hp d e hd he)
      simp [endpointProfile,hd]
  · push Not at he
    simp [endpointProfile,he,hp.le]

/-- `lem:packing` Each profile exceeds the edge budget. -/
theorem outside_not_star (hk : 0 < k) (hm : 0 < m) :
    ¬ InStar n (outsidePoint f a) := by
  intro h
  obtain ⟨w,hw,ht,hq⟩ := (star_weights _).mp h
  have hb := edge_budget f a w hw ht hq
  rw [← hq] at hb
  have hd := total_pos hk hm
  have he (e : Index k m) : 1 / (total k m - 1) ≤ outsidePoint f a (edges f a e) := by
    have hc := edge_card f a e
    have hn : edges f a e ≠ ∅ := by intro h; rw [h] at hc; simp at hc
    have hzero : endpointProfile ∅ (edges f a e) = 0 := by simp [endpointProfile,hn]
    rw [outsidePoint,hzero,sub_zero]
    apply div_le_div_of_nonneg_right _ hd.le
    have hl := Finset.single_le_sum (f := fun i => endpointProfile (edges f a i) (edges f a e))
      (fun i _ => by unfold endpointProfile; split_ifs <;> norm_num) (Finset.mem_univ e)
    simpa only [show endpointProfile (edges f a e) (edges f a e) = 1 by
      simp [endpointProfile,hc]] using hl
  have hn := (Finset.sum_le_sum (fun e _ => he e)).trans hb
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hn
  change total k m * (1 / (total k m - 1)) ≤ 1 at hn
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hd] at hn
  linarith

end StarMoments
