import PathCubics.Fibres

namespace PathCubics

theorem connects_iff_nonempty (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L-2)
    (S : Finset (Bridge L s)) : Connects S ↔ S.Nonempty := by
  classical
  constructor
  · intro h
    by_contra hn
    have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    let p := (lowEquiv L s (by omega)).symm ⟨0,by simp [pairCount]⟩
    let q := (highEquiv L s hL hs).symm ⟨0,by simp [pairCount]⟩
    have hc := h (.inl p) (.inr q)
    have hq : QuadraticConnected (.inl p) (.inr q) := by
      have hstep : @BridgeStep L s ∅ ≤ @QuadraticStep L s := by
        intro u v huv
        simpa [BridgeStep] using huv
      exact Relation.ReflTransGen.mono hstep _ _ hc
    exact no_quadratic_crossing p q hq
  · rintro ⟨b,hb⟩ u v
    have low (p q : Pair L s) :
        Relation.ReflTransGen (BridgeStep S) (.inl p) (.inl q) :=
      Relation.ReflTransGen.single (Or.inl ((quadraticStep_iff _ _).mpr rfl))
    have high (p q : Pair L (L+s)) :
        Relation.ReflTransGen (BridgeStep S) (.inr p) (.inr q) :=
      Relation.ReflTransGen.single (Or.inl ((quadraticStep_iff _ _).mpr rfl))
    have forward : Relation.ReflTransGen (BridgeStep S) (.inl b.1) (.inr b.2) :=
      Relation.ReflTransGen.single (Or.inr ⟨b,hb,Or.inl ⟨rfl,rfl⟩⟩)
    have backward : Relation.ReflTransGen (BridgeStep S) (.inr b.2) (.inl b.1) :=
      Relation.ReflTransGen.single (Or.inr ⟨b,hb,Or.inr ⟨rfl,rfl⟩⟩)
    cases u with
    | inl p =>
      cases v with
      | inl q => exact low p q
      | inr q => exact (low p b.1).trans (forward.trans (high b.2 q))
    | inr p =>
      cases v with
      | inl q => exact (high p b.2).trans (backward.trans (low b.1 q))
      | inr q => exact high p q

/-- Complete minimality classification: exactly one bridge, with arbitrary
endpoints in the two quadratic components. -/
theorem minimalBridges_iff_card_one (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L-2)
    (S : Finset (Bridge L s)) : MinimalBridges S ↔ S.card = 1 := by
  classical
  constructor
  · rintro ⟨hc,hm⟩
    obtain ⟨b,hb⟩ := (connects_iff_nonempty L s hL hs S).mp hc
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨b,hb⟩
    by_contra hn
    have he : (S.erase b).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hb]
      omega
    exact hm b hb ((connects_iff_nonempty L s hL hs _).mpr he)
  · intro hc
    refine ⟨(connects_iff_nonempty L s hL hs S).mpr (Finset.card_pos.mp (by omega)),?_⟩
    intro b hb hcon
    have he := Finset.card_pos.mpr ((connects_iff_nonempty L s hL hs _).mp hcon)
    rw [Finset.card_erase_of_mem hb,hc] at he
    omega

theorem minimalBridges_iff_singleton (L s : ℕ) (hL : 2 ≤ L) (hs : s ≤ L-2)
    (S : Finset (Bridge L s)) : MinimalBridges S ↔ ∃ b, S = {b} := by
  rw [minimalBridges_iff_card_one L s hL hs,Finset.card_eq_one]

/-- Exactly `2(n-2)` independent fibre indices, with `n=L+1`. -/
theorem cubic_index_card (L : ℕ) : Fintype.card (CubicIndex L) = 2 * (L-1) := by
  simp [CubicIndex]

theorem forcedIndex_iff (L : ℕ) (q : CubicIndex L) :
    ForcedIndex L q ↔ q.2.val ≤ 1 ∧ L-2-q.2.val ≤ 1 := by
  simp [ForcedIndex,pairCount_eq_one]

/-- Long paths still require cubics, although none of those individual
binomials is indispensable once `n=L+1` is at least six. -/
theorem no_forced_cubics (L : ℕ) (hL : 5 ≤ L) (q : CubicIndex L) :
    ¬ ForcedIndex L q := by
  rw [forcedIndex_iff]
  have := q.2.isLt
  omega

theorem indispensable_count (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card {q : CubicIndex L // ForcedIndex L q} =
      if L = 2 then 2 else if L = 3 then 4 else if L = 4 then 2 else 0 := by
  classical
  by_cases h₂ : L = 2
  · subst L; decide
  by_cases h₃ : L = 3
  · subst L; decide
  by_cases h₄ : L = 4
  · subst L; decide
  have h₅ : 5 ≤ L := by omega
  have he : IsEmpty {q : CubicIndex L // ForcedIndex L q} :=
    ⟨fun q => no_forced_cubics L h₅ q.1 q.2⟩
  letI := he
  simp [h₂,h₃,h₄]

/-- All choices are counted independently because different transition
multidegrees cannot replace one another. The graph proof above identifies the
actual choices before this dependent-product count is taken. -/
theorem cubic_part_card (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card (CubicPart L) =
      (∏ s : Fin (L-1), (pairCount s.val * pairCount (L-2-s.val))) ^ 2 := by
  classical
  rw [Fintype.card_pi]
  have hcards (s : Fin (L-1)) : Fintype.card (Bridge L s.val) =
      pairCount s.val * pairCount (L-2-s.val) :=
    bridge_card L s.val hL (by have := s.isLt; omega)
  simp_rw [hcards]
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two,pow_two]

/-- A form that avoids factorial parity cases and is convenient for an
output-sensitive enumeration of every permissible cubic part. -/
theorem cubic_part_card_fourth_power (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card (CubicPart L) = (∏ s : Fin (L-1), pairCount s.val) ^ 4 := by
  classical
  rw [cubic_part_card L hL,Finset.prod_mul_distrib]
  have hr : (∏ s : Fin (L-1), pairCount (L-2-s.val)) =
      ∏ s : Fin (L-1), pairCount s.val := by
    apply Fintype.prod_equiv (Fin.revPerm (n := L-1))
    intro s
    congr 1
    simp only [Fin.revPerm_apply,Fin.rev]
    omega
  rw [hr]
  ring

end PathCubics
