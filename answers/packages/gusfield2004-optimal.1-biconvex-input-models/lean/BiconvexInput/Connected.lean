module

public import BiconvexInput.Shift

@[expose] public section
namespace BiconvexInput

theorem band_connected {n : ℕ} (E : BiGraph (Fin n) (Fin n)) (hn : 0 < n)
    (left : ∀ x j : Fin n, j.val ≤ x.val → x.val ≤ j.val+2 → j.val+1 ≤ x.val ∨ x.val = 0 →
      E x j)
    (last : ∀ x : Fin n, x.val+1 = n → E x x) : Connected E := by
  let start : Fin n ⊕ Fin n := .inl ⟨0,hn⟩
  have path (i : ℕ) (h : i < n) :
      Walk E start (.inl ⟨i,h⟩) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have previous := ih (by omega)
      let j : Fin n := ⟨i-1,by omega⟩
      have a : E ⟨i,by omega⟩ j := left _ _ (by dsimp [j];omega) (by dsimp [j];omega)
        (by dsimp [j];omega)
      have b : E ⟨i+1,h⟩ j := left _ _ (by dsimp [j];omega) (by dsimp [j];omega)
        (by dsimp [j];omega)
      exact .step (b := .inr j) (.step previous a) b
  have col (j : Fin n) : ∃ x, E x j := by
    by_cases e : j.val+1 = n
    · exact ⟨j,last j e⟩
    · exact ⟨⟨j.val+1,by omega⟩,left _ _ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)⟩
  apply connected_of_hub start
  intro v
  cases v with
  | inl x => exact (path x.val x.isLt)
  | inr j =>
    obtain ⟨x,hx⟩ := col j
    exact .step ((path x.val x.isLt)) hx

theorem stair_connected {k : ℕ} (hk : 0 < k) : Connected (stair k) := by
  apply band_connected _ (by omega)
  · intro x j a b c
    dsimp [stair,intervals,stairL,stairR]
    split_ifs <;> omega
  · intro x _
    exact stair_diagonal k x

theorem shifted_connected {k : ℕ} (i : Fin k) : Connected (shifted i) := by
  apply band_connected _ (by have := i.isLt;omega)
  · intro x j a b c
    dsimp [shifted,intervals,shiftL,shiftR,stairL,stairR]
    split_ifs <;> omega
  · intro x h
    dsimp [shifted,intervals,shiftL,shiftR,stairL,stairR]
    split_ifs <;> omega

end BiconvexInput
