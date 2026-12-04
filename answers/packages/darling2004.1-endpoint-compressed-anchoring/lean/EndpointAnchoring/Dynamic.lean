import EndpointAnchoring.Core

namespace EndpointAnchoring

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem insert_last {M : Model} {a p b : ℕ} {C : Finset ℕ}
    (hC : Valid M (a, p) C) (hpb : Before M p b) (hb : b < M.n) :
    Valid M (a, b) (insert b C) ∧
    score M (insert b C) = M.weight b + score M C := by
  have hp := valid_bounds hC
  have hn : b ∉ C := by
    intro h
    have hh := hC.2.2.2.1 b h
    have hpb_lt := hpb.1
    omega
  refine ⟨⟨?_, Finset.mem_insert_of_mem hC.2.1, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hb
    · exact hC.1 hx
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_trans hp.1 (le_of_lt hpb.1), le_rfl⟩
    · have hh := hC.2.2.2.1 x hx
      exact ⟨hh.1, le_trans hh.2 (le_of_lt hpb.1)⟩
  · intro x hx y hy hxy
    have hpb_lt := hpb.1
    by_cases hyb : y = b
    · subst y
      have hxC := (Finset.mem_insert.mp hx).resolve_left (ne_of_lt hxy)
      have hxp := (hC.2.2.2.1 x hxC).2
      rcases lt_or_eq_of_le hxp with hlt | heq
      · exact before_trans (hC.2.2.2.2 x hxC p hC.2.2.1 hlt) hpb
      · simpa only [heq] using hpb
    · have hyC := (Finset.mem_insert.mp hy).resolve_left hyb
      have hyle := (hC.2.2.2.1 y hyC).2
      have hxb : x ≠ b := by omega
      have hxC := (Finset.mem_insert.mp hx).resolve_left hxb
      exact hC.2.2.2.2 x hxC y hyC hxy
  · simp [score, hn]

/-- Feasibility does not require enumerating the finite support family. -/
theorem hasBlock_characterization (M : Model) (a b : ℕ) :
    HasBlock M (a, b) ↔ a < M.n ∧ b < M.n ∧ (a = b ∨ Before M a b) := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := hasBlock_iff.mp h
    have hb := valid_bounds hB
    refine ⟨hb.2.1, hb.2.2, ?_⟩
    rcases lt_or_eq_of_le hb.1 with hlt | heq
    · exact Or.inr (hB.2.2.2.2 a hB.2.1 b hB.2.2.1 hlt)
    · exact Or.inl heq
  · rintro ⟨ha, hb, heq | hbefore⟩
    · subst b
      exact hasBlock_iff.mpr ⟨{a}, valid_singleton M a ha⟩
    · exact hasBlock_iff.mpr
        ⟨insert b {a}, (insert_last (valid_singleton M a ha) hbefore hb).1⟩

theorem erase_last {M : Model} {a b : ℕ} {B : Finset ℕ}
    (hB : Valid M (a, b) B) (hab : a < b) :
    ∃ p C, p ∈ predecessors M a b ∧ Valid M (a, p) C ∧
      Before M p b ∧ score M B = M.weight b + score M C := by
  let C := B.erase b
  have ha : a ∈ C := Finset.mem_erase.mpr ⟨ne_of_lt hab, hB.2.1⟩
  have hnon : C.Nonempty := ⟨a, ha⟩
  let p := C.max' hnon
  have hp : p ∈ C := Finset.max'_mem C hnon
  have hpB : p ∈ B := Finset.mem_of_mem_erase hp
  have hpb : p < b := by
    have hh := hB.2.2.2.1 p hpB
    have hn : p ≠ b := (Finset.mem_erase.mp hp).1
    omega
  have hC : Valid M (a, p) C := by
    refine ⟨?_, ha, hp, ?_, ?_⟩
    · exact Finset.Subset.trans (Finset.erase_subset _ _) hB.1
    · intro x hx
      exact ⟨(hB.2.2.2.1 x (Finset.mem_of_mem_erase hx)).1,
        Finset.le_max' C x hx⟩
    · intro x hx y hy hxy
      exact hB.2.2.2.2 x (Finset.mem_of_mem_erase hx)
        y (Finset.mem_of_mem_erase hy) hxy
  have hbefore : Before M p b := hB.2.2.2.2 p hpB b hB.2.2.1 hpb
  refine ⟨p, C, ?_, hC, hbefore, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpb,
      hasBlock_iff.mpr ⟨C, hC⟩, hbefore⟩
  · have heq : insert b C = B := by
      exact Finset.insert_erase hB.2.2.1
    have hn : b ∉ C := Finset.notMem_erase _ _
    rw [← heq]
    simp [score, hn]

theorem predecessors_nonempty {M : Model} {a b : ℕ}
    (h : HasBlock M (a, b)) (hab : a < b) :
    (predecessors M a b).Nonempty := by
  obtain ⟨p, C, hp, _, _, _⟩ := erase_last (best_spec h).1 hab
  exact ⟨p, hp⟩

theorem endpoint_recurrence {M : Model} {a b : ℕ}
    (h : HasBlock M (a, b)) (hab : a < b) :
    value M (a, b) = stepValue M (value M) a b := by
  have hn := predecessors_nonempty h hab
  let s := (predecessors M a b).image (fun p => value M (a, p))
  have hs : s.Nonempty := hn.image (fun p => value M (a, p))
  have hstep : stepValue M (value M) a b = M.weight b + s.max' hs := by
    simp only [stepValue, dif_pos hn, s]
  rw [hstep]
  apply le_antisymm
  · obtain ⟨p, C, hp, hC, _, heq⟩ := erase_last (best_spec h).1 hab
    have hpH := (Finset.mem_filter.mp hp).2.1
    have hle := (best_spec hpH).2 C hC
    have hmax : value M (a, p) ≤ s.max' hs :=
      Finset.le_max' s _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    change score M (best M (a, b)) ≤ _
    rw [heq]
    linarith
  · have hmem : s.max' hs ∈ s := Finset.max'_mem s hs
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem
    have hpH := (Finset.mem_filter.mp hp).2.1
    have hbefore := (Finset.mem_filter.mp hp).2.2
    have hb := (valid_bounds (best_spec h).1).2.2
    have hi := insert_last (best_spec hpH).1 hbefore hb
    have hle := (best_spec h).2 _ hi.1
    rw [hi.2] at hle
    change M.weight b + value M (a, p) ≤ value M (a, b) at hle
    rw [heq] at hle
    exact hle

theorem value_recurrence (M : Model) : Recurrence M (value M) := by
  intro a b h
  constructor
  · intro hab
    subst b
    exact (best_diagonal (valid_bounds (best_spec h).1).2.1).2
  · exact endpoint_recurrence h

theorem stepValue_congr {M : Model} {D F : Endpoint → ℚ} {a b : ℕ}
    (h : ∀ p ∈ predecessors M a b, D (a, p) = F (a, p)) :
    stepValue M D a b = stepValue M F a b := by
  have himage : (predecessors M a b).image (fun p => D (a, p)) =
      (predecessors M a b).image (fun p => F (a, p)) := by
    apply Finset.image_congr
    exact h
  unfold stepValue
  split_ifs with hn
  · simp [himage]
  · rfl

/-- Any table computed from the stated base and predecessor recurrence is exact. -/
theorem recurrence_unique {M : Model} {D : Endpoint → ℚ}
    (hD : Recurrence M D) :
    ∀ a b, HasBlock M (a, b) → D (a, b) = value M (a, b) := by
  intro a b
  revert a
  induction b using Nat.strong_induction_on with
  | ind b ih =>
      intro a h
      have hv := value_recurrence M a b h
      have hd := hD a b h
      by_cases heq : a = b
      · exact (hd.1 heq).trans (hv.1 heq).symm
      · have hlt : a < b := by
          have hh := (valid_bounds (best_spec h).1).1
          omega
        rw [hd.2 hlt, hv.2 hlt]
        apply stepValue_congr
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        exact ih p (Finset.mem_range.mp hmem.1) a hmem.2.1

/-- Candidate and predecessor loop nests are bounded independently of the scores. -/
theorem preprocessing_loop_count (n g : ℕ) :
    ((Finset.range n) ×ˢ (Finset.range n)).card = n * n ∧
    ((Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = n ^ 3 ∧
    ((Finset.range g) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))).card = g * n ^ 2 := by
  simp [Finset.card_product, pow_succ, Nat.mul_assoc]

end
end EndpointAnchoring
