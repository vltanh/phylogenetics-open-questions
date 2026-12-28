import SplitMultiplicity.Defs

namespace SplitMultiplicity

variable {α : Type*} [DecidableEq α]

theorem profile_injective (fixed : α → ℕ) : Function.Injective (profile fixed) := by
  intro a b hab
  apply Finset.ext
  intro s
  have h := congrFun hab s
  by_cases ha : s ∈ a <;> by_cases hb : s ∈ b <;>
    simp [profile, ha, hb] at h ⊢

theorem decode_subset (fixed : α → ℕ) (optional : Finset α) (m : α → ℕ) :
    decode fixed optional m ⊆ optional := by
  exact Finset.filter_subset _ _

theorem profile_admissible (fixed : α → ℕ) (optional a : Finset α)
    (ha : a ⊆ optional) : admissible fixed optional (profile fixed a) := by
  constructor
  · intro s hs
    by_cases h : s ∈ a
    · exact Or.inr (by simp [profile, h])
    · exact Or.inl (by simp [profile, h])
  · intro s hs
    have hn : s ∉ a := fun h => hs (ha h)
    simp [profile, hn]

theorem decode_profile (fixed : α → ℕ) (optional a : Finset α)
    (ha : a ⊆ optional) : decode fixed optional (profile fixed a) = a := by
  ext s
  by_cases h : s ∈ a
  · simp [decode, profile, h, ha h]
  · simp [decode, profile, h]

theorem profile_decode (fixed : α → ℕ) (optional : Finset α) (m : α → ℕ)
    (hm : admissible fixed optional m) : profile fixed (decode fixed optional m) = m := by
  funext s
  by_cases hs : s ∈ optional
  · rcases hm.1 s hs with h | h
    · simp [profile, decode, hs, h]
    · simp [profile, decode, hs, h]
  · simp [profile, decode, hs, hm.2 s hs]

theorem unique_reconstruction (fixed : α → ℕ) (optional : Finset α) (m : α → ℕ) :
    (∃! a : Finset α, a ⊆ optional ∧ profile fixed a = m) ↔
      admissible fixed optional m := by
  constructor
  · rintro ⟨a, ⟨ha, ham⟩, _⟩
    rw [← ham]
    exact profile_admissible fixed optional a ha
  · intro hm
    refine ⟨decode fixed optional m,
      ⟨decode_subset fixed optional m, profile_decode fixed optional m hm⟩, ?_⟩
    intro a ha
    exact profile_injective fixed (ha.2.trans (profile_decode fixed optional m hm).symm)

theorem realizations_count [Fintype α] (fixed : α → ℕ) (optional : Finset α) :
    (optional.powerset.image (profile fixed)).card = 2 ^ optional.card := by
  rw [Finset.card_image_of_injective _ (profile_injective fixed), Finset.card_powerset]

theorem support_preserved [Fintype α] (fixed : α → ℕ) (optional a : Finset α)
    (ha : a ⊆ optional) (hcovered : ∀ s ∈ optional, 0 < fixed s) :
    positiveSupport (profile fixed a) = positiveSupport fixed := by
  ext s
  by_cases hs : s ∈ a
  · have hp := hcovered s (ha hs)
    simp [positiveSupport, profile, hs, hp]
  · simp [positiveSupport, profile, hs]

theorem profile_distance [Fintype α] (fixed : α → ℕ) (a b : Finset α) :
    profileDistance (profile fixed a) (profile fixed b) = (changed a b).card := by
  have hp : ∀ s, Nat.dist (profile fixed a s) (profile fixed b s) =
      if s ∈ changed a b then 1 else 0 := by
    intro s
    unfold profile
    rw [Nat.dist_add_add_left]
    by_cases ha : s ∈ a <;> by_cases hb : s ∈ b <;>
      simp [changed, ha, hb, Nat.dist]
  unfold profileDistance
  simp_rw [hp]
  simp

theorem support_preserved_iff [Fintype α] (fixed : α → ℕ) (allBridges retained : Finset α)
    (hsub : retained ⊆ allBridges) :
    positiveSupport (profile fixed retained) = positiveSupport (profile fixed allBridges) ↔
      ∀ s ∈ allBridges, fixed s = 0 → s ∈ retained := by
  constructor
  · intro heq s hs hz
    have hall : s ∈ positiveSupport (profile fixed allBridges) := by
      simp [positiveSupport, profile, hs]
    rw [← heq] at hall
    by_contra hn
    simp [positiveSupport, profile, hz, hn] at hall
  · intro h
    ext s
    by_cases hs : s ∈ allBridges
    · by_cases hz : fixed s = 0
      · have hr := h s hs hz
        simp [positiveSupport, profile, hs, hr]
      · have hp : 0 < fixed s := Nat.pos_of_ne_zero hz
        by_cases hr : s ∈ retained <;> simp [positiveSupport, profile, hs, hr, hp]
    · have hr : s ∉ retained := fun hr => hs (hsub hr)
      simp [positiveSupport, profile, hs, hr]

end SplitMultiplicity
