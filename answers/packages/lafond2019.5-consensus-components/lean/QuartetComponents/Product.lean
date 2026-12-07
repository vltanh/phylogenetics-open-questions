module

public import QuartetComponents.Defs

@[expose] public noncomputable section

open scoped Classical BigOperators
namespace QuartetComponents

theorem additiveOptimal_iff_coordinates {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℕ) (x : ∀ i, α i) :
    globalBest f x ↔ ∀ i, localBest (f i) (x i) := by
  constructor
  · intro hx i y
    let z := Function.update x i y
    have h := hx z
    unfold additiveScore at h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
    have hsame : (∑ j ∈ Finset.univ.erase i, f j (z j)) =
        ∑ j ∈ Finset.univ.erase i, f j (x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [z, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsame, show z i = y by simp [z]] at h
    omega
  · intro h y
    exact Finset.sum_le_sum (fun i _ => h i (y i))

theorem additiveOptimal_count {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ i, α i → ℕ) :
    Nat.card {x : (∀ i, α i) // globalBest f x} = ∏ i, Nat.card {x : α i // localBest (f i) x} := by
  let e : {x : (∀ i, α i) // globalBest f x} ≃ (∀ i, {x : α i // localBest (f i) x}) :=
    { toFun := fun x i => ⟨x.1 i, (additiveOptimal_iff_coordinates f x.1).mp x.2 i⟩
      invFun := fun x => ⟨fun i => (x i).1, (additiveOptimal_iff_coordinates f _).mpr (fun i => (x i).2)⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by funext i; apply Subtype.ext; rfl }
  rw [Nat.card_congr e, Nat.card_pi]

end QuartetComponents
