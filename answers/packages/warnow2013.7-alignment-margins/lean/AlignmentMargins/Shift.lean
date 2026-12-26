module

public import AlignmentMargins.Defs

@[expose] public section

namespace AlignmentMarginsProof

open AlignmentMargins Finset

private theorem shift_range_nat (m : ℕ) :
    (List.finRange m).flatMap (fun b => [2*b.val, 2*b.val+1]) =
      (List.finRange (2*m)).map Fin.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.finRange_succ_last, List.finRange_succ_last,
      List.finRange_succ_last]
    simpa [List.flatMap_map, List.map_map, Function.comp_def, List.append_assoc] using
      congrArg (fun l => l ++ [2*m, 2*m+1]) ih

private theorem shift_range (m : ℕ) :
    (List.finRange m).flatMap (fun b => [firstPos b, secondPos b]) =
      List.finRange (2*m) := by
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [List.map_flatMap]
  exact shift_range_nat m

private def shift_columns {X : Type*} [DecidableEq X] {m : ℕ} (z : X)
    (s : Finset (Fin m)) (b : Fin m) : Table X (2*m) :=
  if b ∈ s then
    [fun x => if x = z then none else some (firstPos b),
     fun x => some (if x = z then firstPos b else secondPos b),
     fun x => if x = z then some (secondPos b) else none]
  else [fun _ => some (firstPos b), fun _ => some (secondPos b)]

private theorem shift_valid {X : Type*} [DecidableEq X] {m : ℕ} (z : X)
    (s : Finset (Fin m)) : validTable (shifted z s) := by
  intro x
  unfold shifted
  rw [List.filterMap_flatMap, ← shift_range]
  apply List.flatMap_congr
  intro b _
  by_cases hb : b ∈ s <;> by_cases hx : x = z <;> simp [hb, hx]

private def shift_pairs {X : Type*} [DecidableEq X] {m : ℕ} (z i j : X)
    (s : Finset (Fin m)) (b : Fin m) : Finset (Fin (2*m) × Fin (2*m)) :=
  if b ∈ s ∧ i = z then {(firstPos b, secondPos b)}
  else if b ∈ s ∧ j = z then {(secondPos b, firstPos b)}
  else {(firstPos b, firstPos b), (secondPos b, secondPos b)}

private theorem shift_block_pairs {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (h : i = z → j ≠ z) (s : Finset (Fin m)) (b : Fin m) :
    matching (shift_columns z s b) i j = shift_pairs z i j s b := by
  classical
  ext ⟨u,v⟩
  by_cases hi : i = z <;> by_cases hj : j = z <;> by_cases hb : b ∈ s
  all_goals simp [matching, shift_columns, shift_pairs, hi, hj, hb, eq_comm]
  all_goals grind

private theorem shift_matching {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (h : i = z → j ≠ z) (s : Finset (Fin m)) :
    matching (shifted z s) i j = univ.biUnion (shift_pairs z i j s) := by
  classical
  change matching ((List.finRange m).flatMap (shift_columns z s)) i j = _
  ext p
  simp only [mem_biUnion, mem_univ, true_and, ← shift_block_pairs z i j h s,
    matching, mem_filter, List.mem_flatMap, List.mem_finRange]
  aesop

private theorem shift_pairs_pos {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (s : Finset (Fin m)) (b : Fin m) {p : Fin (2*m) × Fin (2*m)}
    (h : p ∈ shift_pairs z i j s b) : p.1.val / 2 = b.val := by
  unfold shift_pairs at h
  split_ifs at h <;> simp only [mem_insert, mem_singleton] at h
  all_goals first | subst p | rcases h with rfl | rfl
  all_goals simp only [firstPos, secondPos]; omega

private theorem shift_disjoint {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (s : Finset (Fin m)) :
    (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (shift_pairs z i j s) := by
  intro b _ c _ hne
  apply disjoint_left.mpr
  intro p hb hc
  exact hne (Fin.ext ((shift_pairs_pos z i j s b hb).symm.trans (shift_pairs_pos z i j s c hc)))

private theorem shift_diag {X : Type*} (L : ℕ) (i j : X) :
    matching (gapless L) i j = univ.diag := by
  classical
  ext ⟨k,l⟩
  simp [matching, gapless, List.mem_finRange, mem_diag]

private theorem shift_positions_ne {m : ℕ} (b : Fin m) : firstPos b ≠ secondPos b := by
  intro h
  have := congrArg Fin.val h
  simp [firstPos, secondPos] at this

private theorem shift_total {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℕ) (r : ℕ)
    (h : ∀ b, f b + (if b ∈ s then r else 0) = 2) :
    ∑ b, f b = 2*m - r*s.card := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun b _ => h b)
  rw [sum_add_distrib, sum_ite_mem] at hh
  simp only [univ_inter, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hh
  rw [Nat.mul_comm r, Nat.mul_comm 2]
  omega

private theorem shift_pair_count {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (s : Finset (Fin m)) (b : Fin m) :
    (shift_pairs z i j s b).card + (if b ∈ s then (if i = z ∨ j = z then 1 else 0) else 0) = 2 ∧
    (shift_pairs z i j s b ∩ univ.diag).card +
      (if b ∈ s then (if i = z ∨ j = z then 2 else 0) else 0) = 2 := by
  have hf := shift_positions_ne b
  by_cases hs : b ∈ s <;> by_cases hi : i = z <;> by_cases hj : j = z <;>
    simp [shift_pairs, hs, hi, hj, hf, hf.symm, mem_diag]

/-- `lem:block` Exact overlap for either orientation of a pair. -/
theorem shifted_size {X : Type*} [DecidableEq X] {m : ℕ} (z i j : X) (h : i ≠ j)
    (s : Finset (Fin m)) :
    (matching (shifted z s) i j).card = 2*m - (if i = z ∨ j = z then s.card else 0) ∧
    (matching (shifted z s) i j ∩ matching (gapless (2*m)) i j).card =
      2*m - (if i = z ∨ j = z then 2*s.card else 0) := by
  rw [shift_matching z i j (fun hi hj => h (hi.trans hj.symm)), shift_diag, biUnion_inter]
  have hd := shift_disjoint z i j s
  have hd' : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun b => shift_pairs z i j s b ∩ univ.diag) := by
    intro b hb c hc hne
    exact (hd hb hc hne).mono inter_subset_left inter_subset_left
  rw [card_biUnion hd, card_biUnion hd']
  constructor
  · simpa only [ite_mul, one_mul, zero_mul] using
      shift_total s _ (if i = z ∨ j = z then 1 else 0) (fun b => (shift_pair_count z i j s b).1)
  · simpa only [ite_mul, zero_mul] using
      shift_total s _ (if i = z ∨ j = z then 2 else 0) (fun b => (shift_pair_count z i j s b).2)

private theorem shift_unaffected {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (hi : i ≠ z) (hj : j ≠ z) (s : Finset (Fin m)) :
    matching (shifted z s) i j = matching (gapless (2*m)) i j := by
  classical
  have eq : matching (shifted z s) i j = matching (shifted z ∅) i j := by
    have h : i = z → j ≠ z := fun _ => hj
    rw [shift_matching z i j h, shift_matching z i j h]
    congr 1
    funext b
    simp [shift_pairs, hi, hj]
  have hg : shifted z (∅ : Finset (Fin m)) = gapless (2*m) := by
    unfold shifted gapless
    rw [← shift_range, List.map_flatMap]
    simp
  rw [eq, hg]

private theorem shift_constant {X : Type*} [DecidableEq X] {m : ℕ} (z i : X)
    (hi : i ≠ z) (s : Finset (Fin m)) (k : Fin (2*m)) :
    (fun _ => some k) ∈ shifted z s ↔ (k,k) ∈ matching (shifted z s) z i := by
  classical
  simp only [matching, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => ⟨_, h, rfl, rfl⟩
  · rintro ⟨c, hc, hc₁, hc₂⟩
    unfold shifted at hc ⊢
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hc
    apply List.mem_flatMap.mpr
    refine ⟨b, hb, ?_⟩
    by_cases hu : b ∈ s
    · simp only [hu, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [hi] at hc₁ hc₂
      exact False.elim (shift_positions_ne b (hc₁.trans hc₂.symm))
    · simp only [hu, ite_false, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl <;> simp only [Option.some.injEq] at hc₁ <;> simp [hc₁]

private theorem shift_tc {X : Type*} [DecidableEq X] {m : ℕ} (z i : X)
    (hi : i ≠ z) (s : Finset (Fin m)) :
    tcCount (shifted z s) =
      (matching (shifted z s) z i ∩ matching (gapless (2*m)) z i).card := by
  classical
  let c := fun k : Fin (2*m) => (fun _ : X => some k)
  have hm : matching (shifted z s) z i ∩ matching (gapless (2*m)) z i =
      (univ.filter fun k => c k ∈ shifted z s).diag := by
    rw [shift_diag]
    ext ⟨k,l⟩
    simp only [mem_inter, mem_diag, mem_filter, mem_univ, true_and]
    by_cases h : k = l <;> simp [h, c, shift_constant z i hi s]
  rw [hm, diag_card]
  unfold tcCount gapless
  rw [List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp [c]

/-- `lem:block` The shift preserves row order and fixes the homology and column counts. -/
theorem shifted_pair_counts {X : Type*} [DecidableEq X] (m : ℕ) (focal i : X)
    (hne : i ≠ focal) (chosen : Finset (Fin m)) :
    validTable (shifted focal chosen) ∧
      (matching (shifted focal chosen) focal i).card = 2 * m - chosen.card ∧
      (matching (shifted focal chosen) focal i ∩ matching (gapless (2*m)) focal i).card =
        2 * m - 2 * chosen.card ∧
      tcCount (shifted focal chosen) = 2 * m - 2 * chosen.card ∧
      (∀ a b, a ≠ focal → b ≠ focal →
        matching (shifted focal chosen) a b = matching (gapless (2*m)) a b) := by
  obtain ⟨hs, ho⟩ := shifted_size focal focal i hne.symm chosen
  simp only [true_or, ite_true] at hs ho
  refine ⟨shift_valid focal chosen, hs, ho, ?_, ?_⟩
  · exact (shift_tc focal i hne chosen).trans ho
  · intro a b ha hb
    exact shift_unaffected focal a b ha hb chosen

private theorem shift_range_sum {m : ℕ} (f : Fin (2*m) → ℝ) :
    ∑ k, f k = ∑ b : Fin m, (f (firstPos b) + f (secondPos b)) := by
  rw [← List.toFinset_finRange, ← List.toFinset_finRange,
    List.sum_toFinset _ (List.nodup_finRange _), List.sum_toFinset _ (List.nodup_finRange _),
    ← shift_range, List.map_flatMap]
  induction List.finRange m with
  | nil => simp
  | cons b t ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
    simp

private theorem shift_sum_aux {X : Type*} [DecidableEq X] {m : ℕ}
    (z i j : X) (h : i ≠ j) (s : Finset (Fin m))
    (f : Fin (2*m) × Fin (2*m) → ℝ) :
    ∑ p ∈ matching (shifted z s) i j, f p =
    (∑ k, f (k,k)) + ∑ b ∈ s,
      (if i = z then
        (f (firstPos b, secondPos b) - f (firstPos b, firstPos b) -
          f (secondPos b, secondPos b))
       else if j = z then
        (f (secondPos b, firstPos b) - f (firstPos b, firstPos b) -
          f (secondPos b, secondPos b))
       else 0) := by
  rw [shift_matching z i j (fun hi hj => h (hi.trans hj.symm)),
    sum_biUnion (shift_disjoint z i j s), shift_range_sum]
  conv_rhs =>
    rhs
    rw [← univ_inter s, ← sum_ite_mem]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases hb : b ∈ s <;> by_cases hi : i = z <;> by_cases hj : j = z <;>
    simp [shift_pairs, hb, hi, hj, shift_positions_ne b]

/-- `lem:block` The score numerator and denominator after shifting any subset of blocks. -/
theorem shifted_sum {X : Type*} [DecidableEq X] {q m : ℕ}
    (rows : X → Fin (2*m) → Fin q) (z i j : X) (h : i ≠ j) (s : Finset (Fin m)) :
    pairedScore rows (shifted z s) i j =
      ((∑ k, score (rows i k) (rows j k)) + ∑ b ∈ s,
        (if i = z then
          (score (rows i (firstPos b)) (rows j (secondPos b)) -
           score (rows i (firstPos b)) (rows j (firstPos b)) -
           score (rows i (secondPos b)) (rows j (secondPos b)))
         else if j = z then
          (score (rows i (secondPos b)) (rows j (firstPos b)) -
           score (rows i (firstPos b)) (rows j (firstPos b)) -
           score (rows i (secondPos b)) (rows j (secondPos b)))
         else 0)) / ((2*m:ℕ) - (if i = z ∨ j = z then (s.card:ℝ) else 0)) := by
  unfold pairedScore
  dsimp only
  congr 1
  · exact shift_sum_aux z i j h s (fun p => score (rows i p.1) (rows j p.2))
  · rw [(shifted_size z i j h s).1]
    have hs : s.card ≤ m := by simpa using card_le_univ s
    split <;> rw [Nat.cast_sub (by omega)]
    simp

end AlignmentMarginsProof
