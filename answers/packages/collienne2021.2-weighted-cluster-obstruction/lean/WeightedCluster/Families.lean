import WeightedCluster.Defs

namespace WeightedCluster

private theorem p_inj (k j : ℕ) : Function.Injective (P k j) := by
  intro r s he
  apply Fin.ext
  have e0 : pRaw j (r.val + 1) 0 ↔ pRaw j (s.val + 1) 0 := by
    change 0 ∈ P k j r ↔ 0 ∈ P k j s; rw [he]
  have e1 : pRaw j (r.val + 1) 1 ↔ pRaw j (s.val + 1) 1 := by
    change 1 ∈ P k j r ↔ 1 ∈ P k j s; rw [he]
  have e2 : pRaw j (r.val + 1) 2 ↔ pRaw j (s.val + 1) 2 := by
    change 2 ∈ P k j r ↔ 2 ∈ P k j s; rw [he]
  have er : pRaw j (r.val + 1) (r.val + 3) ↔ pRaw j (s.val + 1) (r.val + 3) := by
    change r.val + 3 ∈ P k j r ↔ r.val + 3 ∈ P k j s; rw [he]
  have es : pRaw j (r.val + 1) (s.val + 3) ↔ pRaw j (s.val + 1) (s.val + 3) := by
    change s.val + 3 ∈ P k j r ↔ s.val + 3 ∈ P k j s; rw [he]
  have fr : pRaw j (r.val + 1) (r.val + 1) ↔ pRaw j (s.val + 1) (r.val + 1) := by
    change r.val + 1 ∈ P k j r ↔ r.val + 1 ∈ P k j s; rw [he]
  have fs : pRaw j (r.val + 1) (s.val + 1) ↔ pRaw j (s.val + 1) (s.val + 1) := by
    change s.val + 1 ∈ P k j r ↔ s.val + 1 ∈ P k j s; rw [he]
  simp only [pRaw] at e0 e1 e2 er es fr fs
  omega

private theorem q_inj (k j : ℕ) (hj : 1 ≤ j) : Function.Injective (Q k j) := by
  intro r s he
  apply Fin.ext
  have e (x : ℕ) : qRaw j (r.val + 1) x ↔ qRaw j (s.val + 1) x := by
    change x ∈ Q k j r ↔ x ∈ Q k j s; rw [he]
  suffices distinct : ∀ r s : ℕ, r < s →
      (∀ x, qRaw j (r + 1) x ↔ qRaw j (s + 1) x) → False by
    rcases lt_trichotomy r.val s.val with h | h | h
    · exact (distinct _ _ h e).elim
    · exact h
    · exact (distinct _ _ h fun x => (e x).symm).elim
  clear e he r s
  intro r s hrs e
  by_cases ht : s + 1 = j
  · have h := (e 0).mpr (Or.inr (Or.inl ⟨ht, by omega⟩))
    unfold qRaw at h
    omega
  by_cases hs : s ≤ j
  · have h := (e (min (s+3) (j+2))).mpr (by unfold qRaw; omega)
    unfold qRaw at h
    omega
  by_cases hr : r ≤ j
  · have h := (e 0).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    have h' := (e 2).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    unfold qRaw at h h'
    omega
  · have h := (e (s+1)).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    unfold qRaw at h
    omega

private theorem h_inj (k j : ℕ) : Function.Injective (H k j) := by
  intro r s he
  apply Fin.ext
  have e (x : ℕ) : hRaw j (r.val + 1) x ↔ hRaw j (s.val + 1) x := by
    change x ∈ H k j r ↔ x ∈ H k j s; rw [he]
  suffices distinct : ∀ r s : ℕ, r < s →
      (∀ x, hRaw j (r + 1) x ↔ hRaw j (s + 1) x) → False by
    rcases lt_trichotomy r.val s.val with h | h | h
    · exact (distinct _ _ h e).elim
    · exact h
    · exact (distinct _ _ h fun x => (e x).symm).elim
  clear e he r s
  intro r s hrs e
  by_cases hs : s < j
  · have h := (e (s+3)).mpr (Or.inl ⟨by omega, by omega, by omega⟩)
    unfold hRaw at h
    omega
  by_cases hj : s = j
  · have h := (e 0).mpr (Or.inr (Or.inl ⟨by omega, Or.inl rfl⟩))
    unfold hRaw at h
    omega
  have h := (e 1).mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have h' := (e (s+1)).mpr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  unfold hRaw at h h'
  omega

private theorem i_inj (k j : ℕ) (hj : 1 ≤ j) : Function.Injective (I k j) := by
  intro r s he
  apply Fin.ext
  have e (x : ℕ) : iRaw j (r.val + 1) x ↔ iRaw j (s.val + 1) x := by
    change x ∈ I k j r ↔ x ∈ I k j s; rw [he]
  suffices distinct : ∀ r s : ℕ, r < s →
      (∀ x, iRaw j (r + 1) x ↔ iRaw j (s + 1) x) → False by
    rcases lt_trichotomy r.val s.val with h | h | h
    · exact (distinct _ _ h e).elim
    · exact h
    · exact (distinct _ _ h fun x => (e x).symm).elim
  clear e he r s
  intro r s hrs e
  by_cases hs : s + 1 < j
  · have h := (e (s+3)).mpr (Or.inl ⟨by omega, by omega, by omega⟩)
    unfold iRaw at h
    omega
  by_cases hr : s ≤ j
  · have h := (e 0).mpr (by unfold iRaw; omega)
    have h' := (e (s+2)).mpr (by unfold iRaw; omega)
    unfold iRaw at h h'
    omega
  have h := (e 1).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  have h' := (e (s+1)).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  unfold iRaw at h h'
  omega

theorem valid_P (k j : ℕ) (hj : j ≤ k) : Valid (P k j) := by
  refine ⟨?_, ?_, p_inj k j, ?_, ?_⟩
  · intro r x hx
    have hr := r.isLt
    change pRaw j (r.val + 1) x at hx
    simp only [pRaw] at hx
    omega
  · intro r
    by_cases hr : r.val + 1 ≤ j
    · refine ⟨2, 3, by omega, ?_, ?_⟩ <;>
        change pRaw j (r.val + 1) _ <;> simp only [pRaw] <;> omega
    · refine ⟨0, 1, by omega, ?_, ?_⟩ <;>
        change pRaw j (r.val + 1) _ <;> simp only [pRaw] <;> omega
  · intro r s hrs
    have hrs' : r.val < s.val := hrs
    by_cases hs : r.val + 1 ≤ j ∧ s.val = j
    · right
      rw [Set.disjoint_left]
      intro x hx hy
      change pRaw j (r.val + 1) x at hx
      change pRaw j (s.val + 1) x at hy
      simp only [pRaw] at hx hy
      omega
    · left
      intro x hx
      change pRaw j (r.val + 1) x at hx
      change pRaw j (s.val + 1) x
      simp only [pRaw] at hx ⊢
      omega
  · intro r hr
    ext x
    change pRaw j (r.val + 1) x ↔ x ≤ k + 2
    simp only [pRaw]
    omega

theorem valid_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (Q k j) := by
  refine ⟨?_, ?_, q_inj k j hj, ?_, ?_⟩
  · intro r x hx
    have hr := r.isLt
    change qRaw j (r.val + 1) x at hx
    simp only [qRaw] at hx
    omega
  · intro r
    by_cases hr : r.val + 1 < j ∨ r.val = j
    · refine ⟨2, 3, by omega, ?_, ?_⟩ <;>
        change qRaw j (r.val + 1) _ <;> simp only [qRaw] <;> omega
    · refine ⟨0, 1, by omega, ?_, ?_⟩ <;>
        change qRaw j (r.val + 1) _ <;> simp only [qRaw] <;> omega
  · intro r s hrs
    have hrs' : r.val < s.val := hrs
    by_cases hc : (r.val + 1 < j ∧ s.val + 1 = j) ∨
        (r.val + 1 = j ∧ s.val = j)
    · right
      rw [Set.disjoint_left]
      intro x hx hy
      change qRaw j (r.val + 1) x at hx
      change qRaw j (s.val + 1) x at hy
      simp only [qRaw] at hx hy
      omega
    · left
      intro x hx
      change qRaw j (r.val + 1) x at hx
      change qRaw j (s.val + 1) x
      simp only [qRaw] at hx ⊢
      omega
  · intro r hr
    ext x
    change qRaw j (r.val + 1) x ↔ x ≤ k + 2
    simp only [qRaw]
    omega

theorem valid_H (k j : ℕ) (hj : j ≤ k) : Valid (H k j) := by
  refine ⟨?_, ?_, h_inj k j, ?_, ?_⟩
  · intro r x hx
    have hr := r.isLt
    change hRaw j (r.val + 1) x at hx
    simp only [hRaw] at hx
    omega
  · intro r
    by_cases hr : r.val + 1 ≤ j
    · refine ⟨2, 3, by omega, ?_, ?_⟩ <;>
        change hRaw j (r.val + 1) _ <;> unfold hRaw <;> omega
    · by_cases hs : r.val = j
      · refine ⟨0, 2, by omega, ?_, ?_⟩ <;>
          change hRaw j (r.val + 1) _ <;> unfold hRaw <;> omega
      · refine ⟨0, 1, by omega, ?_, ?_⟩ <;>
          change hRaw j (r.val + 1) _ <;> unfold hRaw <;> omega
  · intro r s hrs
    have hrs' : r.val < s.val := hrs
    left
    intro x hx
    change hRaw j (r.val + 1) x at hx
    change hRaw j (s.val + 1) x
    simp only [hRaw] at hx ⊢
    omega
  · intro r hr
    ext x
    change hRaw j (r.val + 1) x ↔ x ≤ k + 2
    simp only [hRaw]
    omega

theorem valid_I (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (I k j) := by
  refine ⟨?_, ?_, i_inj k j hj, ?_, ?_⟩
  · intro r x hx
    have hr := r.isLt
    change iRaw j (r.val + 1) x at hx
    simp only [iRaw] at hx
    omega
  · intro r
    by_cases hr : r.val + 1 < j
    · refine ⟨2, 3, by omega, ?_, ?_⟩ <;>
        change iRaw j (r.val + 1) _ <;> unfold iRaw <;> omega
    · by_cases hs : r.val + 1 = j ∨ r.val = j
      · refine ⟨0, 2, by omega, ?_, ?_⟩ <;>
          change iRaw j (r.val + 1) _ <;> unfold iRaw <;> omega
      · refine ⟨0, 1, by omega, ?_, ?_⟩ <;>
          change iRaw j (r.val + 1) _ <;> unfold iRaw <;> omega
  · intro r s hrs
    have hrs' : r.val < s.val := hrs
    left
    intro x hx
    change iRaw j (r.val + 1) x at hx
    change iRaw j (s.val + 1) x
    simp only [iRaw] at hx ⊢
    omega
  · intro r hr
    ext x
    change iRaw j (r.val + 1) x ↔ x ≤ k + 2
    simp only [iRaw]
    omega

theorem contains_P (k j : ℕ) (hj : j ≤ k) : Contains cherry (P k j) := by
  refine ⟨⟨j, by omega⟩, ?_⟩
  ext x
  change pRaw j (j + 1) x ↔ x ≤ 1
  simp [pRaw]

theorem contains_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Contains cherry (Q k j) := by
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  ext x
  change qRaw j (j - 1 + 1) x ↔ x ≤ 1
  simp only [qRaw]
  omega

end WeightedCluster
