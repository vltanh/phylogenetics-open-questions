module

public import EditRadius.Oppose
public import EditRadius.BitCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem B** (`ext:sample`). A minimal infeasible list of equal length binary words attains the exponential lower bound with multiplicity. -/
theorem binary_obstruction (r t : ℕ) :
    let I := (Fin (r+1) → Bool) × Fin (t+1)
    Fintype.card I = (t+1)*2^(r+1) ∧
    ∃ T : I → Word, (∀ i, inside {0,1} (T i) ∧ (T i).length = (r+1)*(4*r+1)) ∧
      (∀ X, t < (violations T (fun _ => r) X univ).card) ∧
      ∀ S : Finset I, S ⊂ univ → ∃ X, inside {0,1} X ∧ X.length = (r+1)*(4*r+1) ∧
        (violations T (fun _ => r) X S).card ≤ t := by
  classical
  dsimp only
  refine ⟨by simp [Nat.mul_comm],?_⟩
  let I := Bits r × Fin (t+1)
  let T : I → Word := fun i => binary r i.1
  refine ⟨T,fun i => ⟨blocks_inside r _ (r+1),blocks_length ..⟩,?_,?_⟩
  · intro X
    obtain ⟨v,hv⟩ := opposite r X
    let g : Fin (t+1) → I := Prod.mk v
    have subset : univ.image g ⊆ violations T (fun _ => r) X univ := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,hv⟩
    have count := card_le_card subset
    rw [card_image_of_injective _ (fun i j h => congrArg Prod.snd h),
      card_univ,Fintype.card_fin] at count
    exact count
  intro S hS
  obtain ⟨⟨v,k⟩,_,miss⟩ := not_subset.mp hS.2
  let X := binary r (fun i => !(v i))
  refine ⟨X,blocks_inside r _ (r+1),blocks_length ..,?_⟩
  have bounds : violations T (fun _ => r) X S ⊆ univ.image (Prod.mk v) := by
    intro i hi
    obtain ⟨_,bad⟩ := mem_filter.mp hi
    have eq : i.1 = v := by
      by_contra ne
      exact (Nat.not_lt_of_ge (bit_cost r v i.1 ne)) bad
    exact mem_image.mpr ⟨i.2,mem_univ _,by rw [← eq]⟩
  have count : (violations T (fun _ => r) X S).card <
      (univ.image (Prod.mk v : Fin (t+1) → I)).card :=
    card_lt_card ⟨bounds,fun sub =>
      miss (mem_filter.mp (sub (mem_image.mpr ⟨k,mem_univ _,rfl⟩))).1⟩
  have upper := count.trans_le card_image_le
  simpa using upper

end EditRadius
