module

public import BiconvexInput.Stair
public import BiconvexInput.Graphs

@[expose] public section
namespace BiconvexInput

private lemma left_range (k x : ℕ) :
    (x < 8*k → stairL k x = 0) ∧
    (8*k ≤ x → x < 16*k → stairL k x + 8*k ≤ x ∧ x ≤ stairL k x + 8*k + 1) ∧
    (16*k ≤ x → x+1 ≤ stairL k x + 8*k ∧ stairL k x + 8*k ≤ x+2) := by
  unfold stairL
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
private lemma shift_order {k : ℕ} (i : Fin k) (x y : ℕ)
    (lt : shiftL k i.val x < shiftL k i.val y) :
    shiftR k i.val x ≤ shiftR k i.val y := by
  have p := left_range k x
  have q := left_range k y
  have a : y ≤ x → stairL k y ≤ stairL k x := fun h => (stair_order k).1 h
  have h := switch_rows i
  dsimp only at h
  unfold shiftL at lt
  unfold shiftR stairR
  split_ifs at lt ⊢ <;> omega

theorem shifted_biconvex {k : ℕ} (i : Fin k) : Biconvex (shifted i) := by
  apply consistent_graph
  · intro x
    dsimp [shiftR,stairR]
    split_ifs <;> omega
  · intro x y
    exact shift_order i x.val y.val

theorem stair_cover (k : ℕ) : CoverNumber (stair k) (24*k) := by
  refine ⟨⟨Finset.univ,∅,fun x _ _ => Or.inl (Finset.mem_univ x),by simp⟩,?_⟩
  exact matching_lower_bound id id Function.injective_id Function.injective_id (stair_diagonal k)

theorem shifted_upper {k : ℕ} (i : Fin k) :
    ∃ A B, Covers (shifted i) A B ∧ A.card+B.card = 24*k-1 := by
  let a := 8*k+4*i.val
  let left : Fin (24*k-(a+3)) → Fin (24*k) := fun x => ⟨x.val+a+3,by omega⟩
  let right : Fin (a+2) → Fin (24*k) := fun j => ⟨j.val,by dsimp [a] at *; omega⟩
  refine ⟨Finset.univ.image left,Finset.univ.image right,?_,?_⟩
  · intro x y h
    by_cases hi : a+3 ≤ x.val
    · left
      exact Finset.mem_image.mpr ⟨⟨x.val-(a+3),by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp [left]; omega)⟩
    · right
      have bound : y.val < a+2 := by
        have : y.val ≤ shiftR k i.val x.val := h.2
        dsimp [a] at hi ⊢
        unfold shiftR stairR at this
        split_ifs at this <;> omega
      exact Finset.mem_image.mpr ⟨⟨y.val,bound⟩,Finset.mem_univ _,rfl⟩
  · have il : Function.Injective left := by
      intro x y e
      have v := congrArg Fin.val e
      dsimp [left] at v
      exact Fin.ext (by omega)
    have ir : Function.Injective right := fun x y e => Fin.ext (congrArg (@Fin.val (24*k)) e)
    rw [Finset.card_image_of_injective _ il,Finset.card_image_of_injective _ ir]
    simp [a]
    omega

theorem shifted_matching {k : ℕ} (i : Fin k) :
    ∃ u v : Fin (24*k-1) → Fin (24*k),
      Function.Injective u ∧ Function.Injective v ∧ ∀ z, shifted i (u z) (v z) := by
  let a := 8*k+4*i.val
  let c : Fin (24*k) := ⟨16*k+4*i.val,by omega⟩
  let d : Fin (24*k) := ⟨16*k+4*i.val+1,by omega⟩
  let u : Fin (24*k-1) → Fin (24*k) :=
    fun x => ⟨if x.val < a+2 then x.val else x.val+1,by split_ifs <;> omega⟩
  have inj : Function.Injective u := by
    intro x y e
    have h := congrArg Fin.val e
    apply Fin.ext
    dsimp [u] at h
    split_ifs at h <;> omega
  refine ⟨u,(Equiv.swap c d) ∘ u,inj,(Equiv.swap c d).injective.comp inj,?_⟩
  intro z
  have nz : (u z).val ≠ a+2 := by dsimp [u]; split_ifs <;> omega
  have sw := switch_rows i
  dsimp only at sw
  rw [Function.comp_apply]
  by_cases ec : u z = c
  · rw [ec,Equiv.swap_apply_left]
    dsimp only [shifted,intervals,c,d]
    omega
  by_cases ed : u z = d
  · rw [ed,Equiv.swap_apply_right]
    dsimp only [shifted,intervals,c,d]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ec ed]
  have neq₁ : (u z).val ≠ 16*k+4*i.val := fun eq => ec (Fin.ext eq)
  have neq₂ : (u z).val ≠ 16*k+4*i.val+1 := fun eq => ed (Fin.ext eq)
  have diag := stair_diagonal k (u z)
  have rng := left_range k (u z).val
  dsimp only [stair,intervals] at diag
  dsimp only [shifted,intervals,shiftL,shiftR]
  dsimp only [a] at nz
  split_ifs <;> omega

theorem shifted_cover {k : ℕ} (i : Fin k) :
    CoverNumber (shifted i) (24*k-1) := by
  obtain ⟨u,v,iu,iv,h⟩ := shifted_matching i
  exact ⟨shifted_upper i, matching_lower_bound u v iu iv h⟩

end BiconvexInput
