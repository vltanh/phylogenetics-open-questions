module

public import RareLandscape.NNIProduct

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

variable [Fintype V] [Fintype X] [Fintype S] [DecidableEq S] [DecidableEq X]

lemma nni_poly (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b)
    (hc : ∀ y ∈ SinglePatterns P, MinCount T1 F.Q y = MinCount T2 F.Q y ∧
      ∀ T, T = T1 ∨ T = T2 → ∀ η : V → S, LeafMatch T y η →
        HistCount T F.Q η = MinCount T F.Q y → η a = η b) :
    ∀ z : Times V, NonnegTimes T1 z → ∃ w, NonnegTimes T2 w ∧ Length T2 w = Length T1 z ∧
      ∀ y ∈ SinglePatterns P, LeadingPoly T1 P.pi F.Q z y = LeadingPoly T2 P.pi F.Q w y := by
  classical
  intro z hz
  let _ : Nonempty V := ⟨T1.root⟩
  obtain ⟨⟨x,y,h⟩,⟨u,v,g⟩⟩ := switch_exists hab
  let A := switched T1 a b x y
  let B := switched T2 a b u v
  let w : Times V := fun e =>
    z (A (Function.invFunOn B (↑P.topology.arcs : Set (V × V)) e))
  have hw (e) (he : e ∈ P.topology.arcs) : w (B e) = z (A e) := by
    unfold w
    exact congrArg (fun f => z (A f)) ((switch_inj g).leftInvOn_invFunOn he)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro f hf
    rw [← switch_image g] at hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact (hw e he).symm ▸ hz _ (switch_mem h e he)
  · rw [Length,Length,← switch_image h,← switch_image g,sum_image (switch_inj h),
      sum_image (switch_inj g)]
    exact sum_congr rfl hw
  · intro p hp
    obtain ⟨hm,he⟩ := hc p hp
    have hl (η : V → S) : LeafMatch T1 p η ↔ LeafMatch T2 p η := by
      simp only [LeafMatch,← h.swap.1,← g.swap.1]
    have hc' (η : V → S) (hη : η a = η b) :
        HistCount T1 F.Q η = HistCount T2 F.Q η :=
      (switch_hist P F h η hη).trans (switch_hist P F g η hη).symm
    unfold LeadingPoly
    apply sum_congr
    · ext η
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨(hl η).mp h₁, (hc' η (he _ (.inl rfl) η h₁ h₂)).symm.trans (h₂.trans hm)⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨(hl η).mpr h₁, (hc' η (he _ (.inr rfl) η h₁ h₂)).trans (h₂.trans hm.symm)⟩
    · intro η hη
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hη
      have eq := he _ (.inr rfl) η h₁ h₂
      rw [switch_product P F h η eq z,switch_product P F g η eq w]
      congr 1
      apply prod_congr rfl
      intro e he'
      exact congrArg (normalizedJump P F (η e.1) (η e.2)) (hw e he').symm

end RareLandscapeProof
