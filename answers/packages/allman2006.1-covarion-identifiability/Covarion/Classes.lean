import Mathlib.Data.Fintype.EquivFin

/-! The graph of base-changing transitions labels the hidden classes after the
emission map has been recovered. This proof allows one class to be switched off. -/
namespace Covarion

variable {C B : Type*} [Fintype C] [Nonempty B]

/-- Within each active source class all states map to one target class.
Bijectivity on each base fiber forces the same conclusion for a possible
single inactive source class. -/
theorem class_permutation (p : C × B ≃ C × B)
    (base : ∀ i b, (p (i,b)).2 = b) (active : C → Prop)
    (oneOff : ∀ i j, ¬ active i → ¬ active j → i = j)
    (edges : ∀ i, active i → ∀ a b : B, a ≠ b → (p (i,a)).1 = (p (i,b)).1) :
    ∃ σ : C ≃ C, ∀ i b, p (i,b) = (σ i,b) := by
  classical
  let a : B := Classical.choice ‹Nonempty B›
  let fiber (b : B) (i : C) := (p (i,b)).1
  have inj (b : B) : Function.Injective (fiber b) := by
    intro i j h
    have e := p.injective (Prod.ext h ((base i b).trans (base j b).symm))
    exact congrArg Prod.fst e
  have bij (b : B) := (Finite.injective_iff_bijective).mp (inj b)
  have agree (i : C) (hi : active i) (b : B) : fiber b i = fiber a i := by
    by_cases h : b = a
    · rw [h]
    · exact edges i hi b a h
  refine ⟨Equiv.ofBijective (fiber a) (bij a), ?_⟩
  intro i b
  apply Prod.ext _ (base i b)
  change fiber b i = fiber a i
  by_cases hi : active i
  · exact agree i hi b
  · obtain ⟨j, hj⟩ := (bij a).surjective (fiber b i)
    by_cases hjActive : active j
    · have hb : fiber b j = fiber b i := (agree j hjActive b).trans hj
      exact False.elim (hi ((inj b hb) ▸ hjActive))
    · rw [oneOff j i hjActive hi] at hj
      exact hj.symm

end Covarion
