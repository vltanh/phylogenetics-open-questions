module

public import MRPPhase.Model

@[expose] public section

namespace MRPPhase

open Finset

theorem tree_nonempty {m : ℕ} (Y : Leaves m) : Nonempty (MRPPhase.Tree Y) := by
  classical
  let e := Y.orderEmbOfFin rfl
  let bound (i : Fin (Y.card-3)) : (i : ℕ)+2 ≤ Y.card := by
    have hi := i.isLt
    omega
  let initialSegment (i : Fin (Y.card-3)) : Leaves m :=
    Finset.univ.map ((Fin.castLEEmb (bound i)).trans e.toEmbedding)
  let C := Finset.univ.image initialSegment
  have hcard (i : Fin (Y.card-3)) : (initialSegment i).card = (i : ℕ)+2 := by
    simp [initialSegment]
  have hsub (i : Fin (Y.card-3)) : initialSegment i ⊆ Y := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.orderEmbOfFin_mem Y rfl _
  have hmono (i j : Fin (Y.card-3)) (hij : i ≤ j) : initialSegment i ⊆ initialSegment j := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
    have hui := u.isLt
    have hj : (u : ℕ) < (j : ℕ)+2 := by
      have hij' : (i : ℕ) ≤ (j : ℕ) := hij
      omega
    exact Finset.mem_map.mpr ⟨⟨u.val, hj⟩, Finset.mem_univ _, rfl⟩
  refine ⟨⟨C, ?_, ?_, ?_⟩⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨hsub i, by rw [hcard]; omega, ?_, ?_⟩
    · have hi := i.isLt
      rw [Finset.card_sdiff_of_subset (hsub i), hcard]
      omega
    · intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
      have hi := i.isLt
      let u : Fin Y.card := ⟨(i : ℕ)+2, by omega⟩
      refine ⟨e u, Finset.orderEmbOfFin_mem Y rfl u, ?_⟩
      apply e.strictMono
      exact j.isLt
  · intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    rcases le_total i j with h | h
    · exact Or.inl (hmono i j h)
    · exact Or.inr (Or.inl (hmono j i h))
  · have hinj : Function.Injective initialSegment := by
      intro i j he
      have hh := congrArg Finset.card he
      rw [hcard, hcard] at hh
      exact Fin.ext (by omega)
    simp [C, Finset.card_image_of_injective _ hinj]

end MRPPhase
