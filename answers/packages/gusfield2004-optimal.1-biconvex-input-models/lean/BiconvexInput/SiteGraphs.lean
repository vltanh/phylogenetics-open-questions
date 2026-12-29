module

public import BiconvexInput.Sites
public import BiconvexInput.Main

@[expose] public section
namespace BiconvexInput

theorem cover_sites {p q : ℕ} (i : Fin p × Fin q) :
    Function.Injective (@coverCell p q) ∧
    (∀ x y, conflict (sites (coverBase p q) none) x y ↔ Adj (coverBase p q) x y) ∧
    (∀ x y, conflict (sites (coverBase p q) (some (coverCell i))) x y ↔
      Adj (coverPlus i.1 i.2) x y) := by
  have h : ∀ x, ∃ y, coverBase p q x y := fun x => ⟨⟨0,by omega⟩,Or.inr rfl⟩
  have e : includePair (coverBase p q) (some (coverCell i)) = coverPlus i.1 i.2 := by
    funext x y
    simp [includePair,coverPlus,coverCell,Fin.ext_iff,eq_comm]
  refine ⟨coverCell_injective,?_,?_⟩
  · intro x y
    have a : includePair (coverBase p q) none = coverBase p q := by
      funext u v
      simp [includePair]
    rw [conflict_graph _ _ h (by simp),a]
  · intro x y
    rw [conflict_graph _ _ h,e]
    intro a b g
    have := Option.some.inj g
    simp [coverCell,Fin.ext_iff] at this
    simp only [coverBase]
    omega

theorem recognition_sites {p q : ℕ} (i : Fin p × Fin q) :
    Function.Injective (@recognitionCell p q) ∧
    (∀ x y, conflict (sites (recognitionBase p q) none) x y ↔
      Adj (recognitionBase p q) x y) ∧
    (∀ x y, conflict (sites (recognitionBase p q) (some (recognitionCell i))) x y ↔
      Adj (recognitionPlus i.1 i.2) x y) := by
  have h : ∀ x, ∃ y, recognitionBase p q x y := by
    intro x
    by_cases g : x.val ≤ p
    · exact ⟨⟨0,by omega⟩,by dsimp [recognitionBase]; omega⟩
    · exact ⟨⟨1,by omega⟩,Or.inr (Or.inr ⟨by omega,le_rfl⟩)⟩
  have e : includePair (recognitionBase p q) (some (recognitionCell i)) =
      recognitionPlus i.1 i.2 := by
    funext x y
    simp [includePair,recognitionPlus,recognitionCell,Fin.ext_iff,eq_comm]
  refine ⟨recognitionCell_injective,?_,?_⟩
  · intro x y
    have a : includePair (recognitionBase p q) none = recognitionBase p q := by
      funext u v
      simp [includePair]
    rw [conflict_graph _ _ h (by simp),a]
  · intro x y
    rw [conflict_graph _ _ h,e]
    intro a b g
    have := Option.some.inj g
    simp [recognitionCell,Fin.ext_iff] at this
    simp only [recognitionBase]
    omega

end BiconvexInput
