module

public import StarMoments.LiftRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

variable {R U C : Subsets n} {k : ℕ}

theorem distinguish_tip (hu : Disjoint R U) (he : Even (R.card+k)) (hc : C ⊆ R) :
    distinguishes R U C k (k+3) (fun a => attach R U k (lastRow R U (k+3) a)) := by
  have htip (a : Subsets n → Fin n) (ha : ∀ T, a T ∈ C) :=
    terminal_layer hu he a (fun T => hc (ha T))
  refine ⟨fun a ha => attach_layer hu he (htip a ha),?_⟩
  intro a b ha hb q h0 hq hs hs' hh T ht
  have hpos := lift_layer hu he (fun T => hc (ha T)) (htip a ha) h0 hq hs hh T ht
  have ht' := (Finset.mem_powersetCard.mp ht).1
  let X := R.erase (a T) ∪ T
  have hx : X ⊆ R ∪ T := Finset.union_subset_union_left (Finset.erase_subset _ _)
  have hx' : X ⊆ R ∪ U := Finset.union_subset_union (Finset.erase_subset _ _) ht'
  have hd := Finset.disjoint_of_subset_right ht' hu
  have hcard : X.card + 1 = (R ∪ T).card := by
    have hp := Finset.card_pos.mpr (show R.Nonempty from ⟨a T,hc (ha T)⟩)
    rw [Finset.card_union_of_disjoint hd]
    unfold X
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
      (Finset.erase_subset _ _) hd),Finset.card_erase_of_mem (hc (ha T))]
    omega
  rcases restrict_tip hu (fun T => hc (hb T)) ht (htip b hb) hx
    (hs' X hx' hpos) with h|h|h
  · omega
  · omega
  by_contra hne
  have hem : a T ∈ X := by
    rw [h]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hc (ha T)⟩)
  rcases Finset.mem_union.mp hem with ha'|ha'
  · exact (Finset.mem_erase.mp ha').1 rfl
  exact Finset.disjoint_left.mp hd (hc (ha T)) ha'

/-- `lem:distinguish` The recursive rows distinguish arbitrary final choices among the reserved labels. -/
theorem row_family (l : ℕ) (hu : Disjoint R U) (he : Even (R.card+k))
    (hc : C ⊆ R) (hd : C.card + l ≤ R.card) :
    ∃ p, distinguishes R U C k (k+3*(l+1)) p := by
  induction l generalizing R k with
  | zero =>
    rw [zero_add,mul_one]
    exact ⟨_,distinguish_tip hu he hc⟩
  | succ l ih =>
    have hn : ¬ R ⊆ C := fun h => by have := Finset.card_le_card h; omega
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hn
    have hc' : C ⊆ R.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun e => hj' (e ▸ hi),hc hi⟩
    have he' : Even ((R.erase j).card+(k+3)) := by
      rw [Finset.card_erase_of_mem hj]
      rw [Nat.even_iff] at he ⊢
      omega
    obtain ⟨p,hp,hi⟩ := ih (k:=k+3)
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hu) he' hc'
      (by rw [Finset.card_erase_of_mem hj]; omega)
    have ht (a) (ha : ∀ T, a T ∈ C) : tipLayer R U (k+3) (fun _ => j) (p a) :=
      hp a ha
    refine ⟨fun a => attach R U k (p a),fun a ha => attach_layer hu he (ht a ha),?_⟩
    intro a b ha hb q h0 hq hs hs' hh T hT
    have hl : hitsLayer (R.erase j) U (k+3) q :=
      lift_layer hu he (fun _ => hj) (ht a ha) h0 hq hs hh
    exact hi a b ha hb q h0 hq (descend_support hu hj hs)
      (descend_support hu hj hs') hl T (by
        rw [show k+3+3*(l+1) = k+3*(l+1+1) by omega]
        exact hT)

/-- `lem:extract` An elementary subrow can retain any designated positive coordinate. -/
theorem row_at {p : Profile n} {S : Subsets n}
    (h : balanced ((oddList n).map column) p) (hs : 0 < p S) :
    ∃ q ∈ fullRows n, active q ⊆ active p ∧ 0 < q S := by
  induction hcard : (active p).card using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    obtain ⟨q,hq,hqp⟩ := find_elementary h
    by_cases hsq : 0 < q S
    · exact ⟨q,((rows_spec _).1 _).mpr hq,hqp,hsq⟩
    have hne : q ≠ p := fun e => hsq (e.symm ▸ hs)
    obtain ⟨t,_,_,r,hr,hrp,hpair⟩ := cut_row h hq.1 hqp hne
    have he := hpair (unitRow S)
    have hzero := (hq.1.1 S).antisymm (le_of_not_gt hsq)
    simp [pair,unitRow,← hzero] at he
    have hsr : 0 < r S := by
      by_contra! hn
      have := (hr.1 S).antisymm hn
      rw [← this,mul_zero] at he
      exact hs.ne' he
    obtain ⟨v,hv,hvr,hs'⟩ := ih _ ((Finset.card_lt_card hrp).trans_eq hcard) hr hsr rfl
    exact ⟨v,hv,Finset.Subset.trans hvr hrp.1,hs'⟩

theorem start_row {p : Profile n} (h : baseLayer R U 0 p)
    (hu : Disjoint R U) (hr : R.Nonempty) :
    ∃ q ∈ fullRows n, q ∅ = 0 ∧ 0 < q R ∧ supportedOn (R ∪ U) q p := by
  have hp : p R = 1 := by
    rw [h.2.2.2 R (by rw [Finset.disjoint_iff_inter_eq_empty.mp hu.symm]; rfl)]
    simp
  have hz : p ∅ = 0 := by
    rw [h.2.2.2 ∅ (by simp)]
    simp [hr.ne_empty]
  let c := ∑ X, p X
  have hc : 0 < c := Finset.sum_pos' (fun X _ => h.1 X)
    ⟨R,Finset.mem_univ _,by rw [hp]; norm_num⟩
  have hb : balanced ((oddList n).map column) (fun X => p X / c) := by
    refine ⟨fun X => div_nonneg (h.1 X) hc.le,?_,?_⟩
    · rw [← Finset.sum_div,div_self hc.ne']
    · intro v hv
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hv
      have ho := (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).2
      have he := h.2.1 A ho
      unfold pair at *
      simp only [div_mul_eq_mul_div,← Finset.sum_div,he,zero_div]
  obtain ⟨q,hq,hsub,hpos⟩ := row_at (S:=R) hb (by rw [hp]; positivity)
  have hs (X) (hx : 0 < q X) : 0 < p X := by
    have hb' := active_mem.mp (hsub (active_mem.mpr hx))
    simpa using (lt_div_iff₀ hc).mp hb'
  refine ⟨q,hq,?_,hpos,fun X _ => hs X⟩
  exact le_antisymm (le_of_not_gt fun hp' => (hs ∅ hp').ne' hz) (((full_rows_iff q).mp hq).1.1 ∅)

end StarMoments
