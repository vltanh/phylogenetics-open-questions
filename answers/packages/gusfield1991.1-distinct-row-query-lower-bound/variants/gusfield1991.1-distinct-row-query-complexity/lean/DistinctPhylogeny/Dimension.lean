module

public import DistinctPhylogeny.Query

@[expose] public section

namespace DistinctPhylogeny

def MinColumn {R C : Type*} [Fintype R] (M : Data R C) (r : R) (c : C) : Prop :=
  M c r = true ∧ ∀ d, M d r = true → (support M c).card ≤ (support M d).card

theorem minColumn_exists {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (r : R) (hr : ∃ c, M c r = true) : ∃ c, MinColumn M r c := by
  classical
  let S : Finset C := Finset.univ.filter (fun c => M c r = true)
  have hS : S.Nonempty := by obtain ⟨c, hc⟩ := hr; exact ⟨c, by simp [S, hc]⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image S (fun d => (support M d).card) hS
  refine ⟨c, ?_, ?_⟩
  · simpa [S] using hc
  · intro d hd
    exact hmin d (by simp [S, hd])

theorem minimum_support_subset {R C : Type*} [Fintype R]
    (M : Data R C) (hM : Compatible M) (r : R) (c : C) (hc : MinColumn M r c)
    (d : C) (hd : M d r = true) : support M c ⊆ support M d := by
  classical
  rcases hM c d with h | h | h
  · exact h
  · have heq : support M d = support M c := Finset.eq_of_subset_of_card_le h (hc.2 d hd)
    exact heq.symm.subset
  · exact False.elim (Finset.disjoint_left.mp h (by simpa using hc.1) (by simpa using hd))

theorem minColumn_profiles_eq {R C : Type*} [Fintype R]
    (M : Data R C) (hM : Compatible M) (r s : R) (c : C)
    (hr : MinColumn M r c) (hs : MinColumn M s c) :
    (fun d => M d r) = (fun d => M d s) := by
  funext d
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hd
    have := minimum_support_subset M hM r c hr d hd (by simpa using hs.1)
    simpa using this
  · intro hd
    have := minimum_support_subset M hM s c hs d hd (by simpa using hr.1)
    simpa using this

noncomputable def tag {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (r : R) : Option C := by
  classical
  exact if h : ∃ c, M c r = true then some (Classical.choose (minColumn_exists M r h)) else none

theorem tag_injective {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (hM : Compatible M) (hd : DistinctRows M) :
    Function.Injective (tag M) := by
  classical
  intro r s hrs
  apply hd
  by_cases hr : ∃ c, M c r = true
  · by_cases hs : ∃ c, M c s = true
    · simp only [tag, dite_eq_left hr, dite_eq_left hs, Option.some.injEq] at hrs
      have hrc := Classical.choose_spec (minColumn_exists M r hr)
      have hsc := Classical.choose_spec (minColumn_exists M s hs)
      rw [← hrs] at hsc
      exact minColumn_profiles_eq M hM r s _ hrc hsc
    · simp [tag, hr, hs] at hrs
  · by_cases hs : ∃ c, M c s = true
    · simp [tag, hr, hs] at hrs
    · funext d
      have hrd : M d r = false := Bool.eq_false_iff.mpr (by intro h; exact hr ⟨d, h⟩)
      have hsd : M d s = false := Bool.eq_false_iff.mpr (by intro h; exact hs ⟨d, h⟩)
      change M d r = M d s
      rw [hrd, hsd]

theorem distinct_compatible_dimension {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (hM : Compatible M) (hd : DistinctRows M) :
    Fintype.card R ≤ Fintype.card C + 1 := by
  simpa using Fintype.card_le_of_injective (tag M) (tag_injective M hM hd)

theorem too_many_rows_incompatible {R C : Type*} [Fintype R] [Fintype C]
    (M : Data R C) (hd : DistinctRows M) (hsize : Fintype.card C + 1 < Fintype.card R) :
    ¬Compatible M := by
  intro hM
  have := distinct_compatible_dimension M hM hd
  omega

theorem at_most_two_rows_compatible {R C : Type*} [Fintype R]
    (M : Data R C) (hsize : Fintype.card R ≤ 2) : Compatible M := by
  classical
  intro c d
  by_cases hcd : support M c ⊆ support M d
  · exact Or.inl hcd
  by_cases hdc : support M d ⊆ support M c
  · exact Or.inr (Or.inl hdc)
  right; right
  apply Finset.disjoint_left.mpr
  intro x hxc hxd
  obtain ⟨y, hyc, hyd⟩ := Finset.not_subset.mp hcd
  obtain ⟨z, hzd, hzc⟩ := Finset.not_subset.mp hdc
  have hxy : x ≠ y := by intro h; subst y; exact hyd hxd
  have hxz : x ≠ z := by intro h; subst z; exact hzc hxc
  have hyz : y ≠ z := by intro h; subst z; exact hzc hyc
  have hc : ({x, y, z} : Finset R).card = 3 := by simp [hxy, hxz, hyz]
  have hle := Finset.card_le_card (Finset.subset_univ ({x, y, z} : Finset R))
  rw [hc, Finset.card_univ] at hle
  omega

end DistinctPhylogeny
