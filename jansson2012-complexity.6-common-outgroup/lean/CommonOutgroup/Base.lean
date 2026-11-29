import CommonOutgroup.Defs

namespace CommonOutgroup

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem displays_symm {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : Displays H y x z := by
  rcases h with ⟨C, hC, hx, hy, hz⟩
  exact ⟨C, hC, hy, hx, hz⟩

theorem displays_ne_right {H : Hierarchy V} {x y z : Taxon V}
    (h : Displays H x y z) : x ≠ z ∧ y ≠ z := by
  rcases h with ⟨C, hC, hx, hy, hz⟩
  constructor <;> intro heq <;> subst z <;> contradiction

theorem distinctPairs_card :
    Fintype.card (DistinctPairs V) = Fintype.card V * (Fintype.card V - 1) := by
  classical
  let e : {p : V × V // p.1 = p.2} ≃ V :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact Prod.ext rfl p.2
      right_inv := fun _ => rfl }
  have hdiag : Fintype.card {p : V × V // p.1 = p.2} = Fintype.card V :=
    Fintype.card_congr e
  rw [show DistinctPairs V = {p : V × V // ¬ p.1 = p.2} from rfl,
    Fintype.card_subtype_compl, Fintype.card_prod, hdiag]
  simpa only [Nat.mul_one] using
    (Nat.mul_sub_left_distrib (Fintype.card V) (Fintype.card V) 1).symm

theorem ingroup_mem (x : Taxon V) : x ∈ ingroup (V := V) ↔ ∃ v, x = some v := by
  simp [ingroup, eq_comm]

theorem ingroup_card : (ingroup (V := V)).card = Fintype.card V := by
  rw [ingroup, card_image_of_injective _ (Option.some_injective V), card_univ]

theorem canonical_tree (hV : 2 ≤ Fintype.card V) : IsTree (canonical (V := V)) := by
  classical
  refine ⟨by simp [canonical], ?_, ?_⟩
  · intro C hC
    simp only [canonical, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · simpa using (show 2 ≤ Fintype.card V + 1 by omega)
    · simpa [ingroup_card] using hV
  · intro C hC D hD
    simp only [canonical, mem_insert, mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact Or.inl (Subset.refl _)
    · exact Or.inr (Or.inl (subset_univ _))
    · exact Or.inl (subset_univ _)
    · exact Or.inl (Subset.refl _)

theorem canonical_display (x y z : Taxon V) :
    Displays (canonical (V := V)) x y z ↔
      (∃ u, x = some u) ∧ (∃ v, y = some v) ∧ z = none := by
  classical
  constructor
  · rintro ⟨C, hC, hx, hy, hz⟩
    simp only [canonical, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact False.elim (hz (mem_univ _))
    · refine ⟨(ingroup_mem x).mp hx, (ingroup_mem y).mp hy, ?_⟩
      cases z with
      | none => rfl
      | some v => exact False.elim (hz ((ingroup_mem _).mpr ⟨v, rfl⟩))
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, rfl⟩
    refine ⟨ingroup, by simp [canonical], ?_, ?_, ?_⟩ <;> simp [ingroup]

theorem canonical_fits (G : SimpleGraph V) : Fits G (canonical (V := V)) := by
  intro x y hxy
  exact (canonical_display _ _ _).mpr ⟨⟨x, rfl⟩, ⟨y, rfl⟩, rfl⟩

noncomputable def canonicalEquiv : DistinctPairs V ≃ Displayed (canonical (V := V)) := by
  classical
  refine
    { toFun := fun p => ⟨(some p.1.1, some p.1.2, none),
        (by simpa using p.2), (canonical_display _ _ _).mpr
          ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩, rfl⟩⟩
      invFun := fun t => ?_
      left_inv := ?_
      right_inv := ?_ }
  · rcases t with ⟨⟨x, y, z⟩, hxy, ht⟩
    cases x with
    | none =>
        exact False.elim (by simpa only [canonical_display, reduceCtorEq,
          exists_false, false_and] using ht)
    | some x =>
      cases y with
      | none =>
          exact False.elim (by simpa only [canonical_display, reduceCtorEq,
            exists_false, false_and, and_false] using ht)
      | some y =>
        cases z with
        | none => exact ⟨(x, y), by simpa only [Option.some.injEq] using hxy⟩
        | some z =>
            exact False.elim (by simpa only [canonical_display, reduceCtorEq,
              and_false] using ht)
  · intro p
    apply Subtype.ext
    rfl
  · intro t
    apply Subtype.ext
    rcases t with ⟨⟨x, y, z⟩, hxy, ht⟩
    rcases (canonical_display _ _ _).mp ht with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩
    rfl

theorem canonical_oriented_score :
    orientedScore (canonical (V := V)) =
      Fintype.card V * (Fintype.card V - 1) := by
  classical
  exact (Fintype.card_congr (canonicalEquiv (V := V))).symm.trans distinctPairs_card

theorem canonical_score : score (canonical (V := V)) = (Fintype.card V).choose 2 := by
  rw [score, canonical_oriented_score, Nat.choose_two_right]

end CommonOutgroup
