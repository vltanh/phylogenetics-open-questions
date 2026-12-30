module

public import SpectralRecovery.Blocks

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence

theorem grouped_length (n : ℕ) (xs : List ℝ) :
    (groupedFilters n xs).length = xs.length * n := by
  induction xs with
  | nil => simp [groupedFilters]
  | cons x xs ih =>
      unfold groupedFilters at *
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, ih]
      ring

theorem grouped_single (n : ℕ) (xs : List ℝ) (t : ExpTerm)
    (hx : t.node ∈ xs) (ht : t.factors.length < n) :
    applyFactors (groupedFilters n xs) t.value = 0 := by
  induction xs with
  | nil => simp at hx
  | cons x xs ih =>
      change applyFactors (List.replicate n x ++ groupedFilters n xs) t.value = 0
      rw [applyFactors_append]
      rcases List.mem_cons.mp hx with h | h
      · subst x
        rw [applyFactors_commute]
        have hz : applyFactors (List.replicate n t.node) t.value = 0 := by
          obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ht
          rw [hd, Nat.add_comm, List.replicate_add, applyFactors_append]
          have h0 : applyFactors (List.replicate (t.factors.length + 1) t.node)
            t.value = 0 := term_annihilation t
          rw [h0, applyFactors_zero]
        rw [hz, applyFactors_zero]
      · rw [ih h, applyFactors_zero]

theorem grouped_annihilation (n : ℕ) (xs : List ℝ) (ts : List ExpTerm)
    (hx : ∀ t ∈ ts, t.node ∈ xs) (ht : ∀ t ∈ ts, t.factors.length < n) :
    applyFactors (groupedFilters n xs) (termSum ts) = 0 := by
  induction ts with
  | nil => exact applyFactors_zero _
  | cons t ts ih =>
      have h := grouped_single n xs t (hx t (by simp)) (ht t (by simp))
      have hu := ih (fun u hm => hx u (List.mem_cons_of_mem _ hm))
        (fun u hm => ht u (List.mem_cons_of_mem _ hm))
      rw [termSum, applyFactors_add, h, hu]
      funext k
      simp

theorem cleared_nodes (ps : List LaplacePiece) (xs : List ℝ)
    (hx : ∀ p ∈ ps, p.leftNode ∈ xs ∧ p.rightNode ∈ xs) :
    ∀ t ∈ clearedTerms ps, t.node ∈ xs := by
  induction ps with
  | nil => simp [clearedTerms]
  | cons p ps ih =>
      intro t ht
      simp only [clearedTerms, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | rfl | ⟨u,hu,rfl⟩
      · exact (hx p (by simp)).1
      · exact (hx p (by simp)).2
      · exact ih (fun q hm => hx q (List.mem_cons_of_mem _ hm)) u hu

/-- `lem:filter` A common endpoint node needs only one filter power, even if it contributes to many edges in both profiles. -/
theorem grouped_determination (ps qs : List LaplacePiece) (xs : List ℝ)
    (hp : ∀ p ∈ ps, 0 < p.rate ∧ p.leftNode ∈ xs ∧ p.rightNode ∈ xs)
    (hq : ∀ q ∈ qs, 0 < q.rate ∧ q.leftNode ∈ xs ∧ q.rightNode ∈ xs)
    (hinit : ∀ k < xs.length * (ps.length + qs.length), sampleSum ps k = sampleSum qs k) :
    sampleSum ps = sampleSum qs := by
  let rs := ps ++ qs.map negatePiece
  have hlen : rs.length = ps.length + qs.length := by simp [rs]
  have hall : ∀ p ∈ rs, 0 < p.rate ∧ p.leftNode ∈ xs ∧ p.rightNode ∈ xs := by
    intro p hm
    rcases List.mem_append.mp hm with h | h
    · exact hp p h
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h
    exact hq q hq'
  have hpos := fun p h => (hall p h).1
  have hh := grouped_annihilation rs.length xs (clearedTerms rs)
    (cleared_nodes rs xs (fun p h => (hall p h).2)) (clearedTerms_degree rs)
  have hdiff (k : ℕ) : sampleSum rs k = sampleSum ps k - sampleSum qs k := by
    simp only [rs, sampleSum_append, sampleSum_negate, sub_eq_add_neg]
  have hzero : termSum (clearedTerms rs) = 0 := by
    apply factors_zero_of_prefix _ _ hh
    intro k hk
    rw [grouped_length, hlen] at hk
    rw [← clearing_identity rs hpos k, hdiff, hinit k hk, sub_self, mul_zero]
  funext k
  have h := congrFun hzero k
  rw [← clearing_identity rs hpos k, hdiff, Pi.zero_apply] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (commonDenominator_positive rs hpos k).ne')

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem grouped_piece (E : ι → ExpEdge) (hE : ∀ i, (E i).Valid) (hL : Linked E)
    (ν : ℝ) (hν : 0 < ν) (xs : List ℝ)
    (hxs : ∀ t ∈ births E, Real.exp (-ν*t) ∈ xs) :
    ∀ p ∈ (flatten E).map (pieceFromEdge ν),
      0 < p.rate ∧ p.leftNode ∈ xs ∧ p.rightNode ∈ xs := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  refine ⟨div_pos (hE i).1 hν, hxs _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩), ?_⟩
  cases hd : (E i).death with
  | none => simpa [pieceFromEdge, hd] using hxs 0 hL.1
  | some d => simpa [pieceFromEdge, hd] using hxs d (hL.2 i d hd)

theorem flatten_length (E : ι → ExpEdge) : (flatten E).length = Fintype.card ι := by
  simp [flatten]

theorem birth_union_bound (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hL : Linked E) (hR : Linked F) :
    (births E ∪ births F).card + 1 ≤ Fintype.card ι + Fintype.card κ := by
  have hi : 1 ≤ (births E ∩ births F).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨hL.1,hR.1⟩⟩
  have hl : (births E).card ≤ Fintype.card ι :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hr : (births F).card ≤ Fintype.card κ :=
    Finset.card_image_le.trans_eq Finset.card_univ
  exact (Nat.add_le_add_left hi _).trans
    ((Finset.card_union_add_card_inter _ _).le.trans (Nat.add_le_add hl hr))

/-- `thm:masks` A fixed linked match-mask law determines the density off its finite event set. Rates and event times may repeat. -/
theorem fixed_mask_profile (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hs : ∀ i, 0 ≤ (E i).birth) (ht : ∀ j, 0 ≤ (F j).birth)
    (hL : Linked E) (hR : Linked F) (ν : ℝ) (hν : 0 < ν) (L : ℕ)
    (hsize : (births E ∪ births F).card * (Fintype.card ι + Fintype.card κ) ≤ L+1)
    (hz : ∀ w : List Bool, w.length = L →
      maskLaw (profileDensity E) ν w = maskLaw (profileDensity F) ν w) :
    ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t := by
  let xs := (births E ∪ births F).toList.map (fun t => Real.exp (-ν*t))
  have hnodes : ∀ t ∈ births E ∪ births F, Real.exp (-ν*t) ∈ xs :=
    fun t h => List.mem_map.mpr ⟨t, Finset.mem_toList.mpr h, rfl⟩
  apply all_samples_profile E F hE hF hs ht hν
  apply grouped_determination _ _ xs
    (grouped_piece E hE hL ν hν xs (fun t h => hnodes t (Finset.mem_union_left _ h)))
    (grouped_piece F hF hR ν hν xs (fun t h => hnodes t (Finset.mem_union_right _ h)))
  intro k hk
  simp only [xs, List.length_map, Finset.length_toList, flatten_length] at hk
  exact same_profile_samples E F hE hF hs ht hν hz k (by omega)

theorem uniform_bound (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hL : Linked E) (hR : Linked F) (B : ℕ)
    (hp : Fintype.card ι ≤ B) (hq : Fintype.card κ ≤ B) :
    (births E ∪ births F).card * (Fintype.card ι + Fintype.card κ) ≤
      (2*B-1)*(2*B)-1+1 := by
  have h := birth_union_bound E F hL hR
  exact (Nat.mul_le_mul (show (births E ∪ births F).card ≤ 2*B-1 by omega)
    (show Fintype.card ι + Fintype.card κ ≤ 2*B by omega)).trans (by omega)

end
end SpectralRecovery
