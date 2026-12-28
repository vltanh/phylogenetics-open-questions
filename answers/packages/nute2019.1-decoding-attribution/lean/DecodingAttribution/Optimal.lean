module
public import DecodingAttribution.Partition

@[expose] public noncomputable section
namespace DecodingAttribution

private lemma tail_bound {m : ℕ} (draws : List (Alignment m)) (T : Alignment m)
    (h : ∀ C ∈ T, C.Nonempty ∧ (draws.filter fun D => decide (C ∈ D)).length =
       if C.card = 1 then 2 else 1) :
    weightedScore draws T ≤ 2*(T.map Finset.card).sum ∧
    (2*(T.map Finset.card).sum ≤ weightedScore draws T →
      T.length = (T.map Finset.card).sum ∧ pairs T = ∅) := by
  induction T with
  | nil => simp [weightedScore, pairs]
  | cons C t ih =>
    obtain ⟨hne, hc⟩ := h C List.mem_cons_self
    obtain ⟨hle,he⟩ := ih fun D hd => h D (List.mem_cons_of_mem C hd)
    have hw : weightedScore draws (C :: t) =
        C.card * (if C.card = 1 then 2 else 1) + weightedScore draws t := by
      simp only [weightedScore, List.map_cons, List.sum_cons, hc]
    rw [hw, List.map_cons, List.sum_cons]
    by_cases ha : C.card = 1
    · have hz : columnPairs C = ∅ := by
        obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp ha
        ext e
        simp only [columnPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1,h2⟩,hlt⟩
        rw [h1,h2] at hlt
        exact lt_irrefl _ hlt
      rw [ite_eq_left ha]
      refine ⟨by omega, ?_⟩
      intro hgt
      obtain ⟨l,p⟩ := he (by omega)
      simp [pairs, hz, p, l, ha, Nat.add_comm]
    have hc0 := Finset.card_pos.mpr hne
    rw [ite_eq_right ha, mul_one]
    omega

theorem singleton_optimum {m : ℕ} (lengths : Counts m) (draws : List (Alignment m))
    (H : Column m) (candidate : Alignment m)
    (init : ∀ A ∈ draws, ∃ T, A = H :: T ∧ H ∉ T)
    (hn : H.Nonempty) (hp : ∃ i, 0 < lengths i)
    (freq : ∀ A ∈ draws, ∀ C ∈ A, C ≠ H →
      (draws.filter fun D => decide (C ∈ D)).length = if C.card = 1 then 2 else 1)
    (fit : Feasible lengths draws candidate)
    (value : weightedScore draws candidate = H.card * draws.length + 2*((∑ i, lengths i) - H.card)) :
    Maximizes lengths draws candidate ∧
      ∀ B, Maximizes lengths draws B →
        B.length = 1 + ((∑ i, lengths i) - H.card) ∧ pairs B = pairs [H] := by
  have bound (B : Alignment m) (hB : Feasible lengths draws B) :
      weightedScore draws B ≤ weightedScore draws candidate ∧
      (weightedScore draws candidate ≤ weightedScore draws B →
       B.length = 1 + ((∑ i, lengths i) - H.card) ∧ pairs B = pairs [H]) := by
    obtain ⟨T, rfl, hT, orig⟩ := starts_anchor lengths draws H B hB init hn hp
    have ht := tail_bound draws T (by
      intro C hC
      obtain ⟨A, hA, hd⟩ := orig C hC
      exact ⟨(hB.1.1 C (List.mem_cons_of_mem H hC)).1, freq _ hA C hd (by rintro rfl; contradiction)⟩)
    have full : (draws.filter fun D => decide (H ∈ D)) = draws := by
      apply List.filter_eq_self.mpr
      intro A ha
      obtain ⟨_, rfl, _⟩ := init A ha
      exact decide_eq_true List.mem_cons_self
    have start : weightedScore draws (H :: T) =
        H.card * draws.length + weightedScore draws T := by
      simp only [weightedScore, List.map_cons, List.sum_cons, full]
    have size := total_width lengths _ hB.1
    rw [List.map_cons, List.sum_cons] at size
    rw [start, value, ← size, Nat.add_sub_cancel_left]
    refine ⟨Nat.add_le_add_left ht.1 _, fun ge => ?_⟩
    obtain ⟨l,p⟩ := ht.2 (by omega)
    simp [pairs, p, l, Nat.add_comm]
  exact ⟨⟨fit, fun B hb => (bound B hb).1⟩, fun B hb => (bound B hb.1).2 (hb.2 _ fit)⟩

end DecodingAttribution
