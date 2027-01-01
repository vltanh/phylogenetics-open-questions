module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 4** (`lem:profile`). Size of the event label alphabet. -/
theorem profile_count (r : ℕ) :
    Fintype.card (Shape r) = 4*(radix r)^7 := by
  simp [Shape]
  ring

theorem profile_length (P : Grid) (r : ℕ) (W : Word) (prev : Option Event)
    (s : List Event) : (profile P r W prev s).length = s.length := by
  induction s generalizing prev with
  | nil => rfl
  | cons a s ih => simp only [profile, List.length_cons, ih]

private theorem emit_count (j : ℕ) (a : Event) :
    (a.emit.toFinset.image fun c => (j,2,c)).card ≤ 1 :=
  card_image_le.trans (by cases a.emit <;> simp)

private theorem label_count (P : Grid) (j : ℕ) (a : Event) :
    (labelKeys P j a).card ≤ 3 := by
  unfold labelKeys
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (emit_count j a) 1)

/-- **Lemma 5** (`lem:keys`). Upper bound on the number of tagged keys of a script. -/
theorem key_count (P : Grid) (j : ℕ) (s : List Event) :
    (traceKeys P j s).card ≤ 3*s.length := by
  induction s generalizing j with
  | nil => simp [traceKeys]
  | cons a s ih =>
    rw [traceKeys, List.length_cons, Nat.mul_succ, Nat.add_comm _ 3]
    exact (card_union_le ..).trans (Nat.add_le_add (label_count ..) (ih _))

theorem around_count (v d : ℕ) : (around v d).card ≤ 2*d+1 := by
  unfold around
  exact card_image_le.trans_eq (card_range _)

private theorem local_count (P : Grid) (r : ℕ) (a : Event) :
    (localView P r a).card ≤ r*(4*G r + 8*H r + 3) := by
  unfold localView
  refine (card_biUnion_le_card_mul _ _ (4*G r + 8*H r + 3) ?_).trans_eq (by rw [card_range])
  intro j _
  calc
    _ ≤ (2*(2*G r)+1) + (2*(4*H r)+1) + 1 := by
      refine (card_union_le ..).trans (Nat.add_le_add ?_ (emit_count j a))
      exact (card_union_le ..).trans (Nat.add_le_add
        (card_image_le.trans (around_count ..)) (card_image_le.trans (around_count ..)))
    _ = _ := by omega

/-- **Lemma 5** (`lem:keys`). Upper bound on a query from a row script of length at most twice the radius. -/
theorem query_count (P : Grid) (r : ℕ) (s : List Event) (hs : s.length ≤ 2*r) :
    (query P r s).card ≤ querySize r := by
  unfold query querySize
  rw [Nat.mul_assoc (2*r)]
  exact (card_biUnion_le_card_mul _ _ _ fun a _ => local_count P r a).trans
    (Nat.mul_le_mul_right _ (s.toFinset_card_le.trans hs))

end EditRadius
