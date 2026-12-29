module
public import SparseQuest.Model

@[expose] public noncomputable section
namespace SparseQuest

private lemma nested_bound {α : Type*} [DecidableEq α] (W : Finset α)
    (F : Finset (Split α)) (nonempty : 0 < W.card) (lam : CompatibleSet F)
    (inW : ∀ A ∈ F, A ⊆ W ∧ 2 ≤ A.card) : F.card + 1 ≤ W.card := by
  induction W using Finset.strongInductionOn generalizing F with
  | _ W ih =>
    have erase_bound : F.card ≤ (F.erase W).card + 1 := by
      by_cases h : W ∈ F
      · exact (Finset.card_erase_add_one h).ge
      · rw [Finset.erase_eq_of_notMem h]
        omega
    rcases Finset.eq_empty_or_nonempty (F.erase W) with hz | hn
    · rw [hz, Finset.card_empty] at erase_bound
      by_cases h : W ∈ F
      · have := (inW W h).2
        omega
      · rw [Finset.erase_eq_of_notMem h] at hz
        simpa [hz] using nonempty
    obtain ⟨C, hc, maximal⟩ := Finset.exists_max_image (F.erase W) Finset.card hn
    obtain ⟨diff, member⟩ := Finset.mem_erase.mp hc
    obtain ⟨sub, size⟩ := inW C member
    have left : C ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub, diff⟩
    have total := Finset.card_sdiff_add_card_eq_card sub
    have smaller := Finset.card_lt_card left
    have right : W \ C ⊂ W :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun eq => by
        have eq' := congrArg Finset.card eq
        omega⟩
    have mem {p : Split α → Prop} [DecidablePred p] {A : Split α}
        (ha : A ∈ (F.erase W).filter p) : A ∈ F :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have comp (p : Split α → Prop) [DecidablePred p] : CompatibleSet ((F.erase W).filter p) :=
      fun A ha B hb => lam A (mem ha) B (mem hb)
    have l := ih C left _ (by omega) (comp (fun A => A ⊆ C))
      (fun A h => ⟨(Finset.mem_filter.mp h).2, (inW A (mem h)).2⟩)
    have right_sub (A : Split α) (ha : A ∈ (F.erase W).filter fun A => ¬ A ⊆ C) : A ⊆ W \ C := by
      obtain ⟨hA, out⟩ := Finset.mem_filter.mp ha
      have rev : ¬ C ⊆ A := fun h => out (Finset.eq_of_subset_of_card_le h (maximal A hA)).ge
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨(inW A (mem ha)).1 hx, ?_⟩
      intro hxC
      exact lam A (mem ha) C member ⟨Finset.sdiff_nonempty.mpr out,
        Finset.sdiff_nonempty.mpr rev, x, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
    have r := ih (W \ C) right _ (by omega) (comp (fun A => ¬ A ⊆ C))
      (fun A h => ⟨right_sub A h, (inW A (mem h)).2⟩)
    have partition := Finset.card_filter_add_card_filter_not (s := F.erase W) (fun A => A ⊆ C)
    omega

theorem compatibleCard {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (Y : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (compatible : CompatibleSet Y) (valid : ∀ A ∈ Y, ValidSplit V r A) :
    Y.card ≤ V.card - 3 := by
  let W := V.erase r
  have size : W.card + 1 = V.card := Finset.card_erase_add_one inV
  have sub (A : Split α) (h : A ∈ Y) : A ⊆ W :=
    Finset.subset_erase.mpr ⟨(valid A h).1, (valid A h).2.1⟩
  have absent : W ∉ Y := by
    intro h
    have sides := (valid W h).2.2.2
    rw [Finset.sdiff_erase_self inV, Finset.card_singleton] at sides
    omega
  have fits (A : Split α) (ha : A ∈ insert W Y) : A ⊆ W ∧ 2 ≤ A.card := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨Finset.Subset.refl _, by omega⟩
    · exact ⟨sub A ha, (valid A ha).2.2.1⟩
  have ext : CompatibleSet (insert W Y) := by
    intro A ha B hb hc
    rcases Finset.mem_insert.mp ha with rfl | hA
    · exact (Finset.sdiff_nonempty.mp hc.2.1) (fits B hb).1
    rcases Finset.mem_insert.mp hb with rfl | hB
    · exact (Finset.sdiff_nonempty.mp hc.1) (sub A hA)
    exact compatible A hA B hB hc
  have bound := nested_bound W (insert W Y) (by omega) ext fits
  rw [Finset.card_insert_of_notMem absent] at bound
  omega

theorem binaryMaximal {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (T Y : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ Y) (compatible : CompatibleSet Y)
    (valid : ∀ A ∈ Y, ValidSplit V r A) : Y = T := by
  apply (Finset.eq_of_subset_of_card_le contained _).symm
  rw [binary.2.2]
  exact compatibleCard V r Y inV enough compatible valid

end SparseQuest
