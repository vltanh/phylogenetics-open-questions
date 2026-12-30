import MultiSpam.Defs

namespace MultiSpam

open scoped BigOperators

noncomputable section

/-- A maximal independent set supplies a cut incident to every nonisolated vertex. -/
theorem nonisolated_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (hne : ∀ a, ∃ b, G.Adj a b) :
    ∃ c : V → Bool, ∀ a, ∃ b, G.Adj a b ∧ c a ≠ c b := by
  classical
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hI := (G.isIndepSet_iff).mp hS.isIndepSet
  have dominate : ∀ a, a ∉ S → ∃ b ∈ S, G.Adj a b := by
    intro a ha
    by_contra h
    push_neg at h
    have hJ : G.IsIndepSet (↑(insert a S) : Set V) := by
      rw [G.isIndepSet_iff]
      intro x hx y hy hxy
      have hx' : x = a ∨ x ∈ S := by simpa using hx
      have hy' : y = a ∨ y ∈ S := by simpa using hy
      rcases hx' with rfl | hx'
      · rcases hy' with rfl | hy'
        · exact fun _ => hxy rfl
        · exact h y hy'
      · rcases hy' with rfl | hy'
        · exact fun hxa => h x hx' hxa.symm
        · exact hI hx' hy' hxy
    have hcard := hS.maximum (insert a S) hJ
    rw [Finset.card_insert_of_notMem ha] at hcard
    omega
  refine ⟨fun a => decide (a ∈ S), ?_⟩
  intro a
  by_cases ha : a ∈ S
  · obtain ⟨b, hab⟩ := hne a
    have hb : b ∉ S := by
      intro hb
      exact hI ha hb hab.ne hab
    exact ⟨b, hab, by simp [ha, hb]⟩
  · obtain ⟨b, hb, hab⟩ := dominate a ha
    exact ⟨b, hab, by simp [ha, hb]⟩

/-- Exact complete-fiber criterion for every finite taxon set and a symmetric score
    whose global minimum is attained at two distinct symbols. -/
theorem complete_fiber_iff {V S : Type*} [Finite V] [Nonempty V]
    (s : S → S → ℤ) (minimum t : ℤ) (R : V → V → ℤ)
    (hR : ∀ a b, R a b = R b a) (hs : ∀ x y, s x y = s y x)
    (lower : ∀ x y, minimum ≤ s x y)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum) :
    completeFiber s t R ↔ safeMargin minimum t R := by
  classical
  constructor
  · intro hfull
    by_contra hsafe
    have hbad : ∀ a, ∃ b, b ≠ a ∧ R a b < t - minimum := by
      intro a
      by_contra h
      apply hsafe
      exact ⟨a, fun b hb => le_of_not_gt fun hlt => h ⟨b,hb,hlt⟩⟩
    let G := failureGraph minimum t R hR
    have hne : ∀ a, ∃ b, G.Adj a b := by
      intro a
      obtain ⟨b, hba, hscore⟩ := hbad a
      exact ⟨b, Ne.symm hba, hscore⟩
    obtain ⟨c, hc⟩ := nonisolated_cut G hne
    let z : V → S := fun a => if c a then u else v
    obtain ⟨a, ha⟩ := hfull z
    obtain ⟨b, hab, hcolor⟩ := hc a
    have hmin : s (z a) (z b) = minimum := by
      cases hca : c a <;> cases hcb : c b <;>
        simp_all [z, hs v u]
    have hscore := ha b (Ne.symm hab.1)
    rw [hmin] at hscore
    have hbadscore : R a b < t - minimum := hab.2
    omega
  · rintro ⟨a, ha⟩ z
    refine ⟨a, ?_⟩
    intro b hba
    have hb := ha b hba
    have hl := lower (z a) (z b)
    omega

theorem score_symmetric (x y : Base) : score x y = score y x := by
  cases x <;> cases y <;> rfl

theorem score_bounds (x y : Base) : -125 ≤ score x y ∧ score x y ≤ 100 := by
  cases x <;> cases y <;> norm_num [score]

theorem dna_complete_fiber {V : Type*} [Finite V] [Nonempty V]
    (t : ℤ) (R : V → V → ℤ) (hR : ∀ a b, R a b = R b a) :
    completeFiber score t R ↔ safeMargin (-125) t R := by
  exact complete_fiber_iff score (-125) t R hR score_symmetric
    (fun x y => (score_bounds x y).1) .C .G (by decide) rfl

/-- No acceptance-preserving decision that cannot inspect the held-out column
    can retain a rest configuration outside the complete fiber. -/
theorem maximal_rest_rule {V S Y : Type*} (s : S → S → ℤ) (t : ℤ)
    (R : Y → V → V → ℤ) (B : Y → Prop)
    (safe : ∀ y, B y → ∀ z, accepts s t (R y) z) :
    ∀ y, B y → completeFiber s t (R y) := by
  exact safe

end
end MultiSpam
