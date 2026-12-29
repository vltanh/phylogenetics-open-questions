module

public import CommonOutgroup.LowerBound

@[expose] public section
namespace CommonOutgroup

open Finset

variable {s : ℕ}

@[simp] theorem none_not_side (b : Bool) : (none : Taxon (TwoBlocks s)) ∉ side b := by
  simp [side]

@[simp] theorem some_mem_side (b c : Bool) (i : Fin s) :
    some (b, i) ∈ side c ↔ b = c := by
  simp [side]

theorem side_card (b : Bool) : (side (s := s) b).card = s := by
  have heq : side (s := s) b = (univ : Finset (Fin s)).image (fun i => some (b, i)) := by
    ext x
    cases x with
    | none => simp
    | some x => rcases x with ⟨c, i⟩; simp [eq_comm]
  have hinj : Function.Injective (fun i : Fin s => some (b, i)) := by
    intro i j h
    exact congrArg Prod.snd (Option.some.inj h)
  rw [heq, card_image_of_injective _ hinj]
  simp

theorem side_disjoint {b c : Bool} (hbc : b ≠ c) :
    Disjoint (side (s := s) b) (side c) := by
  rw [disjoint_left]
  intro x hx hy
  cases x with
  | none => exact none_not_side b hx
  | some x =>
    rcases x with ⟨d, i⟩
    exact hbc (((some_mem_side d b i).mp hx).symm.trans ((some_mem_side d c i).mp hy))

theorem separated_tree (hs : 2 ≤ s) : IsTree (separated s) := by
  refine ⟨by simp [separated], ?_, ?_⟩
  · intro C hC
    simp only [separated, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · simp only [card_univ, Fintype.card_option, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      omega
    · simpa only [side_card] using hs
    · simpa only [side_card] using hs
  · intro C hC D hD
    simp only [separated, mem_insert, mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact Or.inl (Subset.refl _)
    · exact Or.inr (Or.inl (subset_univ _))
    · exact Or.inr (Or.inl (subset_univ _))
    · exact Or.inl (subset_univ _)
    · exact Or.inl (Subset.refl _)
    · exact Or.inr (Or.inr (side_disjoint (by decide)))
    · exact Or.inl (subset_univ _)
    · exact Or.inr (Or.inr (side_disjoint (by decide)))
    · exact Or.inl (Subset.refl _)

theorem separated_display (x y z : Taxon (TwoBlocks s)) :
    Displays (separated s) x y z ↔
      ∃ b : Bool, x ∈ side b ∧ y ∈ side b ∧ z ∉ side b := by
  constructor
  · rintro ⟨C, hC, hx, hy, hz⟩
    simp only [separated, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact False.elim (hz (mem_univ _))
    · exact ⟨false, hx, hy, hz⟩
    · exact ⟨true, hx, hy, hz⟩
  · rintro ⟨b, hx, hy, hz⟩
    refine ⟨side b, ?_, hx, hy, hz⟩
    cases b <;> simp [separated]

@[simp] theorem separated_none_first (y z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) none y z := by
  rw [separated_display]
  simp

@[simp] theorem separated_none_second (x z : Taxon (TwoBlocks s)) :
    ¬ Displays (separated s) x none z := by
  rw [separated_display]
  simp

theorem separated_some_none (b c : Bool) (i j : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), none) ↔
      b = c ∧ i ≠ j := by
  change some (b, i) ≠ some (c, j) ∧
    Displays (separated s) (some (b, i)) (some (c, j)) none ↔ _
  rw [separated_display]
  simp only [some_mem_side, none_not_side, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hne, d, hbd, hcd⟩
    have hbc := hbd.trans hcd.symm
    exact ⟨hbc, fun hij => hne (congrArg some (Prod.ext hbc hij))⟩
  · rintro ⟨rfl, hij⟩
    exact ⟨fun h => hij (congrArg Prod.snd (Option.some.inj h)), b, rfl, rfl⟩

theorem separated_some_some (b c d : Bool) (i j k : Fin s) :
    OrientedDisplay (separated s) (some (b, i), some (c, j), some (d, k)) ↔
      b = c ∧ i ≠ j ∧ d ≠ b := by
  change some (b, i) ≠ some (c, j) ∧
    Displays (separated s) (some (b, i)) (some (c, j)) (some (d, k)) ↔ _
  rw [separated_display]
  simp only [some_mem_side]
  constructor
  · rintro ⟨hne, e, hbe, hce, hde⟩
    have hbc := hbe.trans hce.symm
    exact ⟨hbc, (fun hij => hne (congrArg some (Prod.ext hbc hij))), fun hdb => hde (hdb.trans hbe)⟩
  · rintro ⟨rfl, hij, hdb⟩
    exact ⟨(fun h => hij (congrArg Prod.snd (Option.some.inj h))), b, rfl, rfl, hdb⟩

noncomputable def separatedEquiv :
    (Bool × DistinctPairs (Fin s) × Option (Fin s)) ≃ Displayed (separated s) := by
  classical
  let encode : Bool × DistinctPairs (Fin s) × Option (Fin s) → Displayed (separated s) :=
    fun p => ⟨(some (p.1, p.2.1.1.1), some (p.1, p.2.1.1.2),
      p.2.2.map (fun k => (!p.1, k))), by
        cases h : p.2.2 with
        | none => simpa [h, separated_some_none] using p.2.1.2
        | some k =>
          apply (separated_some_some _ _ _ _ _ _).mpr
          exact ⟨rfl, p.2.1.2, by cases p.1 <;> decide⟩⟩
  let decode : Displayed (separated s) →
      Bool × DistinctPairs (Fin s) × Option (Fin s) := fun t => by
    rcases t with ⟨⟨x, y, z⟩, ht⟩
    cases x with
    | none => exact False.elim (separated_none_first _ _ ht.2)
    | some x =>
      cases y with
      | none => exact False.elim (separated_none_second _ _ ht.2)
      | some y =>
        rcases x with ⟨b, i⟩
        rcases y with ⟨c, j⟩
        cases z with
        | none => exact (b, ⟨(i, j), ((separated_some_none _ _ _ _).mp ht).2⟩, none)
        | some z =>
          exact (b, ⟨(i, j), ((separated_some_some _ _ _ _ _ _).mp ht).2.1⟩,
            some z.2)
  refine ⟨encode, decode, ?_, ?_⟩
  · rintro ⟨b, p, z⟩
    cases z <;> rfl
  · rintro ⟨⟨x, y, z⟩, ht⟩
    cases x with
    | none => exact False.elim (separated_none_first _ _ ht.2)
    | some x =>
      cases y with
      | none => exact False.elim (separated_none_second _ _ ht.2)
      | some y =>
        rcases x with ⟨b, i⟩
        rcases y with ⟨c, j⟩
        apply Subtype.ext
        cases z with
        | none =>
          have hbc := ((separated_some_none _ _ _ _).mp ht).1
          subst c
          rfl
        | some z =>
          rcases z with ⟨d, k⟩
          have h := (separated_some_some _ _ _ _ _ _).mp ht
          have hbc := h.1
          subst c
          have hdb : d = !b := by cases b <;> cases d <;> simp_all
          subst d
          rfl

theorem separated_oriented_score :
    orientedScore (separated s) = 2 * (s * (s - 1) * (s + 1)) := by
  classical
  have h := (Fintype.card_congr (separatedEquiv (s := s))).symm
  unfold orientedScore
  rw [h]
  simp only [Fintype.card_prod, Fintype.card_bool, distinctPairs_card,
    Fintype.card_fin, Fintype.card_option]

theorem separated_score : score (separated s) = denseTotal s := by
  rw [score, separated_oriented_score]
  simp [denseTotal]

theorem two_block_optimum_score :
    score (canonical (V := TwoBlocks s)) = optimumTotal s := by
  rw [score, canonical_oriented_score]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, optimumTotal]
  simp [mul_assoc]

end CommonOutgroup
