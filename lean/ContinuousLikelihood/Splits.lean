module

public import ContinuousLikelihood.Model

@[expose] public noncomputable section

namespace ContinuousLikelihood

private theorem side_containing_links {n : ℕ} {T : Sides n} {A : Side n} {E : Link n}
    (hT : compatible T) (hA : A.Nontrivial) (hE : linked A E)
    (B : Side n) (hB : B.Nonempty)
    (hlinks : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E a b →
      ∃ C ∈ T, a ∈ C ∧ b ∈ C ∧ B ⊆ Cᶜ) :
    ∃ C ∈ T, A ⊆ C ∧ B ⊆ Cᶜ := by
  let S : Sides n := {C | C ∈ T ∧ (A ∩ C).Nonempty ∧ B ⊆ Cᶜ}
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hA.nonempty
    obtain ⟨a, ha, b, hb, hax, hbx, hab⟩ :=
      hE {x} ⟨x, hx, rfl⟩ hA.not_subset_singleton
    obtain ⟨C, hC, haC, _, hBC⟩ := hlinks a ha b hb (fun e => hbx (e ▸ hax)) hab
    exact ⟨C, hC, ⟨a, ha, haC⟩, hBC⟩
  obtain ⟨C, ⟨hC, hAC, hBC⟩, hmax⟩ := S.toFinite.exists_maximal hS
  refine ⟨C, hC, ?_, hBC⟩
  by_contra h
  obtain ⟨a, ha, b, hb, haC, hbC, hab⟩ := hE C hAC h
  obtain ⟨D, hD, haD, hbD, hBD⟩ := hlinks a ha b hb (fun e => hbC (e ▸ haC)) hab
  obtain ⟨z, hz⟩ := hB
  have nested := hT.2 C hC D hD ⟨a, haC, haD⟩ ⟨z, hBC hz, hBD hz⟩
  have hCD := nested.resolve_right (fun hDC => hbC (hDC hbD))
  have hDS : D ∈ S := ⟨hD, ⟨a, ha, haD⟩, hBD⟩
  exact hbC (hmax hDS hCD hbD)

/-- Connected pairs on the two sides suffice to force a split.  Paper `lem:links`. -/
theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
  have hA : A.Nontrivial := hi.1
  have opposite : ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, c ≠ d → F c d →
      ∃ C ∈ T, c ∈ C ∧ d ∈ C ∧ A ⊆ Cᶜ := by
    intro c hc d hd hcd hFcd
    have links : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → E a b →
        ∃ C ∈ T, a ∈ C ∧ b ∈ C ∧ ({c, d} : Side n) ⊆ Cᶜ := by
      intro a ha b hb hab hEab
      obtain ⟨C, hC, haC, hbC, hcC, hdC⟩ := hall a ha b hb c hc d hd hab hcd hEab hFcd
      exact ⟨C, hC, haC, hbC, Set.pair_subset hcC hdC⟩
    obtain ⟨C, hC, hAC, hpair⟩ :=
      side_containing_links hT hA hE {c, d} ⟨c, Set.mem_insert _ _⟩ links
    obtain ⟨hcC, hdC⟩ := Set.pair_subset_iff.mp hpair
    exact ⟨Cᶜ, hT.1 C hC, hcC, hdC, by simpa only [compl_compl] using hAC⟩
  obtain ⟨C, hC, hsub, hdisj⟩ := side_containing_links hT hi.2 hF A hA.nonempty opposite
  have hEq : C = Aᶜ := Set.Subset.antisymm (Set.subset_compl_comm.mp hdisj) hsub
  simpa only [hEq, compl_compl] using hT.1 C hC

end ContinuousLikelihood
