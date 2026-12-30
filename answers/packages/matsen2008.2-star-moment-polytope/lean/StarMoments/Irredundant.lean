module

public import StarMoments.LowerBound

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem other_row (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    ((fullRows n).erase p).Nonempty := by
  have h := rows_lower_bound (k := 1) (m := 1) (by decide) (by decide) hn
  rw [← Finset.card_pos,Finset.card_erase_of_mem hp]
  omega

theorem escape_data (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    1 ≤ (∑ S, outside p S) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ fullRows n, r ≠ p → δ ≤ pair r (outside p) := by
  let R := (fullRows n).erase p
  have he : elementary ((oddList n).map column) p := ((rows_spec _).1 _).mp hp
  have hb (r) (hr : r ∈ R) := ((full_rows_iff _).mp (Finset.mem_erase.mp hr).2).1
  have hs (r) (hr : r ∈ R) : ¬ active r ⊆ active p :=
    fun h => (Finset.mem_erase.mp hr).1 (he.2 r (hb r hr) h)
  obtain ⟨r,hr⟩ := other_row hn hp
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (hs r hr)
  have hi' : outside p i = 1 := ite_eq_right (mt active_mem.mpr hi)
  have hsum := Finset.single_le_sum (f := outside p) (fun _ _ => by
    unfold outside; split <;> norm_num) (Finset.mem_univ i)
  obtain ⟨δ,hδ,hgap⟩ := outside_gap p hb hs
  exact ⟨hi' ▸ hsum,δ,hδ,fun r hw hrp => hgap r (Finset.mem_erase.mpr ⟨hrp,hw⟩)⟩

theorem row_witness {p : Profile n} (hp : p ∈ fullRows n) {t : ℝ}
    (ht : 0 < ∑ S, (outside p S - t))
    (hr : ∀ r ∈ fullRows n, r ≠ p → t < pair r (outside p)) :
    ∃ q : Profile n, normalized q ∧
      score p q = -t / (∑ S, (outside p S - t)) ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q := by
  let z := ∑ S, (outside p S - t)
  let w (S) := (outside p S - t) / z
  have hw : ∑ S, w S = 1 := by
    unfold w
    rw [← Finset.sum_div,div_self ht.ne']
  have hs (r) (h : r ∈ fullRows n) :
      score r (endpointSum w) = (pair r (outside p) - t) / z := by
    rw [score_endpoints h,← pair_subtract ((full_rows_iff _).mp h).1]
    simp [pair,w,Finset.sum_div,mul_div_assoc]
  refine ⟨endpointSum w,endpoint_sum_normalized _ hw,?_,?_⟩
  · rw [hs p hp,pair_outside ((full_rows_iff _).mp hp).1,zero_sub]
  · intro r h hne
    rw [hs r h]
    exact div_pos (sub_pos.mpr (hr r h hne)) ht

/-- `thm:essential` Every inequality has a strict boundary witness and a strict violation. -/
theorem irredundant (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    (∃ q : Profile n, InStar n q ∧ score p q = 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) ∧
    (∃ q : Profile n, normalized q ∧ score p q < 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) := by
  obtain ⟨hs,δ,hδ,hgap⟩ := escape_data hn hp
  have h0 : 0 < ∑ S, (outside p S - 0) := by simpa using one_pos.trans_le hs
  obtain ⟨u,hu,hp0,hu'⟩ := row_witness hp h0
    (fun r h he => hδ.trans_le (hgap r h he))
  simp only [neg_zero,zero_div] at hp0
  have hin : InStar n u := by
    apply (full_iff_halfspaces _).mpr
    refine ⟨hu,?_⟩
    intro r hr
    by_cases he : r = p
    · rw [he,hp0]
    · exact (hu' r hr he).le
  let N := (Fintype.card (Subsets n) : ℝ)
  have hn' : 0 < N := by unfold N; positivity
  let t := min (δ/2) (1/N/2)
  have ht : 0 < t := by unfold t; positivity
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have hm : t * N ≤ 1 / 2 := by
    calc
      _ ≤ 1/N/2 * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le
      _ = _ := by field_simp
  have hsum : 0 < ∑ S, (outside p S - t) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change 0 < (∑ S, outside p S) - N * t
    linarith
  obtain ⟨v,hv,hvp,hv'⟩ := row_witness hp hsum
    (fun r h he => htδ.trans_le (hgap r h he))
  exact ⟨⟨u,hin,hp0,hu'⟩,v,hv,hvp.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos ht) hsum),hv'⟩

end StarMoments
