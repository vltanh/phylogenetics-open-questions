module

public import NetworkMoments.Defs

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section

variable {α κ : Type*}

/-- Restrict a colour-preserving permutation to one actual colour fibre. -/
def restrictFibre (f g : α → κ) (e : colourPreserving f g) (c : κ) :
    {a // g a = c} ≃ {a // f a = c} where
  toFun a := ⟨e.val a, (e.property a).trans a.property⟩
  invFun a := ⟨e.val.symm a, by
    rw [← e.property (e.val.symm a), e.val.apply_symm_apply]
    exact a.property⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp

/-- A permutation respecting a colouring is exactly one bijection in each fibre. -/
def fibresEquiv (f g : α → κ) :
    colourPreserving f g ≃ (∀ c, {a // g a = c} ≃ {a // f a = c}) where
  toFun e := restrictFibre f g e
  invFun es := ⟨Equiv.ofFiberEquiv es, Equiv.ofFiberEquiv_map es⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv es := by
    funext c
    apply Equiv.ext
    rintro ⟨a, ha⟩
    subst c
    rfl

theorem fibre_card [Fintype α] [DecidableEq κ] (f : α → κ) (c : κ) :
    Fintype.card {a // f a = c} = colourProfile f c := by
  simp [colourProfile, Fintype.card_subtype]

/-- The factorial count is derived by an explicit equivalence, not supplied as an assumption. -/
theorem colour_preserving_card [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) :
    Fintype.card (colourPreserving f g) =
      if colourProfile f = colourProfile g then
        ∏ c, (colourProfile g c).factorial else 0 := by
  classical
  by_cases h : colourProfile f = colourProfile g
  · simp only [h, ite_true]
    rw [ Fintype.card_congr (fibresEquiv f g), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro c hc
    let e : {a // g a = c} ≃ {a // f a = c} := Fintype.equivOfCardEq (by
      rw [fibre_card, fibre_card, h])
    rw [Fintype.card_equiv e, fibre_card]
  · simp only [h, ite_false]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun e => h ?_⟩
    funext c
    simpa only [fibre_card] using (Fintype.card_congr (restrictFibre f g e c)).symm

theorem sum_indicator {Ω : Type*} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    (∑ ω, if p ω then (1 : ℚ) else 0) = Fintype.card {ω // p ω} := by
  classical
  simp [Fintype.card_subtype]

/-- Exact matching probability for arbitrary finite colourings, including empty fibres. -/
theorem average_colour_match [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (f g : α → κ) :
    average (fun e : Equiv.Perm α => if (∀ a, f (e a) = g a) then 1 else 0) =
      colourProbability f g := by
  classical
  rw [average, sum_indicator]
  change ((Fintype.card (colourPreserving f g) : ℚ) / Fintype.card (Equiv.Perm α)) = _
  rw [colour_preserving_card, Fintype.card_perm]
  by_cases h : colourProfile f = colourProfile g <;> simp [colourProbability, h]

theorem membership_match_iff [DecidableEq α] (e : Equiv.Perm α) (A B : Finset α) :
    (∀ a, membershipColour A (e a) = membershipColour B a) ↔
      A = B.map e.toEmbedding := by
  classical
  constructor
  · intro h
    ext x
    have hx := h (e.symm x)
    simpa [membershipColour, Finset.mem_map_equiv] using hx
  · rintro rfl a
    simp [membershipColour]

theorem pair_match_iff [DecidableEq α] (e : Equiv.Perm α)
    (A A' B B' : Finset α) :
    (∀ a, pairColour A A' (e a) = pairColour B B' a) ↔
      A = B.map e.toEmbedding ∧ A' = B'.map e.toEmbedding := by
  rw [← membership_match_iff e A B, ← membership_match_iff e A' B']
  simp only [pairColour, Prod.mk.injEq, forall_and]

end
end NetworkMoments
