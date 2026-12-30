module

public import LeafBudget.Main

@[expose] public section
namespace LeafBudget

theorem mem_lift_succ (V : Finset ℕ) (v : ℕ) : v + 1 ∈ lift V ↔ v ∈ V := by
  simp [lift, Nat.succ_eq_add_one]

theorem lift_card (V : Finset ℕ) : (lift V).card = V.card + 1 := by
  classical
  have hzero : 0 ∉ V.image Nat.succ := by simp
  rw [lift, Finset.card_insert_of_notMem hzero,
    Finset.card_image_of_injective V Nat.succ_injective]

theorem pair_proper {p : ℕ × ℕ} (hp : p.1 ≠ p.2) : Proper (PairTriplet p) := by
  dsimp [Proper, PairTriplet]
  omega

theorem pair_support_lift (p : ℕ × ℕ) (V : Finset ℕ) :
    support (PairTriplet p) ⊆ lift V ↔ p.1 ∈ V ∧ p.2 ∈ V := by
  simp [support, PairTriplet, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, lift]

theorem outgroup_mass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : mass E PairTriplet w (lift V) = edgeMass E w V := by
  classical
  unfold mass edgeMass
  apply Finset.sum_congr rfl
  intro p hp
  simp only [pair_support_lift]

theorem absent_outgroup_zero (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (S : Finset ℕ) (hzero : 0 ∉ S) : mass E PairTriplet w S = 0 := by
  classical
  unfold mass
  apply Finset.sum_eq_zero
  intro p hp
  have hnot : ¬support (PairTriplet p) ⊆ S := by
    intro h
    apply hzero
    exact h (by simp [support, PairTriplet])
  simp [hnot]

theorem lift_unlift {S : Finset ℕ} (hzero : 0 ∈ S) : lift (unlift S) = S := by
  classical
  ext x
  by_cases hx : x = 0
  · subst x
    simp [lift, hzero]
  · constructor
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact False.elim (hx h)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have hzS : z ∈ S := (Finset.mem_erase.mp hz).2
        convert hzS using 2
        exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hz0)
    · intro h
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨x.pred, ?_, Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hx)⟩
      apply Finset.mem_image.mpr
      exact ⟨x, Finset.mem_erase.mpr ⟨hx, h⟩, rfl⟩

theorem unlift_subset {U S : Finset ℕ} (hS : S ⊆ lift U) : unlift S ⊆ U := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hyU := hS (Finset.mem_erase.mp hy).2
  rcases Finset.mem_insert.mp hyU with hz | hs
  · exact False.elim ((Finset.mem_erase.mp hy).1 hz)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    simpa using hz

theorem unlift_card {S : Finset ℕ} (hzero : 0 ∈ S) :
    (unlift S).card + 1 = S.card := by
  rw [← lift_card, lift_unlift hzero]

theorem outgroup_tree {U : Finset ℕ} (hU : U.Nonempty) :
    TreeOn (lift U) (complete (lift U) {U.image Nat.succ}) := by
  classical
  apply complete_tree (by simp [lift])
  · intro C hC
    have heq : C = U.image Nat.succ := Finset.mem_singleton.mp hC
    subst C
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hU
      exact ⟨Nat.succ x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    · intro x hx
      exact Finset.mem_insert.mpr (Or.inr hx)
  · intro A hA B hB
    have ha : A = U.image Nat.succ := Finset.mem_singleton.mp hA
    have hb : B = U.image Nat.succ := Finset.mem_singleton.mp hB
    subst A; subst B
    exact Or.inl (Finset.Subset.refl _)

theorem outgroup_compatible (E : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (hU : U.Nonempty) (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) :
    Compatible E PairTriplet (lift U) (complete (lift U) {U.image Nat.succ}) := by
  classical
  refine ⟨outgroup_tree hU, ?_⟩
  intro p hp
  obtain ⟨hl, hr, hne⟩ := hE p hp
  refine ⟨pair_proper hne, (pair_support_lift p U).mpr ⟨hl, hr⟩,
    U.image Nat.succ, ?_, ?_, ?_, ?_⟩
  · simp [complete]
  · exact Finset.mem_image.mpr ⟨p.1, hl, rfl⟩
  · exact Finset.mem_image.mpr ⟨p.2, hr, rfl⟩
  · simp [PairTriplet]

theorem outgroup_positive_threshold (E : Finset (ℕ × ℕ))
    (w : (ℕ × ℕ) → ℚ) (hw : ∀ p ∈ E, 0 ≤ w p)
    (U : Finset ℕ) (hU : U.Nonempty)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2)
    (k : ℕ) (b : ℚ) (hb : 0 < b) :
    (∃ S H, BudgetFeasible (lift U) (k + 1) S ∧ TreeOn S H ∧
      b ≤ score E PairTriplet w S H) ↔
    ∃ V, V ⊆ U ∧ V.card = k ∧ b ≤ edgeMass E w V := by
  classical
  rw [compatible_budget_threshold E PairTriplet w hw
    (outgroup_compatible E U hU hE)]
  constructor
  · rintro ⟨S, hS, hscore⟩
    have hzero : 0 ∈ S := by
      by_contra h
      rw [absent_outgroup_zero E w S h] at hscore
      exact (not_le_of_gt hb) hscore
    refine ⟨unlift S, unlift_subset hS.1, ?_, ?_⟩
    · have hcard := unlift_card hzero
      exact Nat.succ.inj (hcard.trans hS.2.1)
    · rw [← outgroup_mass, lift_unlift hzero]
      exact hscore
  · rintro ⟨V, hVU, hcard, hscore⟩
    refine ⟨lift V, ⟨?_, ?_, by simp [lift]⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hzero | hpos
      · exact Finset.mem_insert.mpr (Or.inl hzero)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpos
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v, hVU hv, rfl⟩))
    · rw [lift_card, hcard]
    · rw [outgroup_mass]
      exact hscore

end LeafBudget
