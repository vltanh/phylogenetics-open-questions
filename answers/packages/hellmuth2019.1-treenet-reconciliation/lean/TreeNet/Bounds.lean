module
public import TreeNet.Count
@[expose] public section
namespace TreeNet.Gene
variable {V E : Type*} [Fintype V] [Fintype E]

/-- The number of all assignments, before enforcing any event constraint. -/
theorem all_assignments (T : Gene V) :
    Nat.card (Maps E T) = (Fintype.card V + Fintype.card E) ^ size T := by
  classical
  induction T with
  | leaf s =>
    change Nat.card (Location V E) = _ ^ 1
    simp [Location,Nat.card_eq_fintype_card,Fintype.card_sum]
  | node ev k kids ih =>
    let (i : Fin (k+2)) := mapsFintype (E := E) (kids i)
    change Nat.card (Location V E × (∀ i, Maps E (kids i))) =
      _ ^ (1 + ∑ i, size (kids i))
    rw [Nat.card_prod, Nat.card_pi, pow_add, pow_one, Finset.prod_congr rfl (fun i _=>ih i)]
    rw [Finset.prod_pow_eq_pow_sum]
    simp [Location,Nat.card_eq_fintype_card,Fintype.card_sum]

theorem answer_bound (N : Network V E) (T : Gene V) :
    (∑ p, table N T p) ≤ (Fintype.card V + Fintype.card E) ^ size T := by
  classical
  let := mapsFintype (E := E) T
  rw [count_maps, ←all_assignments (E := E)]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

end TreeNet.Gene
