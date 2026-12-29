module

public import FrequencyUniqueness.Defs

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

open Finset

variable {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C]

omit [DecidableEq X] [Fintype C] in
@[simp] theorem mem_shore (H : X → C → Bool) (c : C) (b : Bool) (x : X) :
    x ∈ shore H c b ↔ H x c = b := by simp [shore]

omit [Fintype C] in
theorem shore_compl (H : X → C → Bool) (c : C) (b : Bool) :
    (shore H c b)ᶜ = shore H c (!b) := by
  ext x
  cases h : H x c <;> cases b <;> simp [h]

theorem shores_complement_closed (H : X → C → Bool) : ComplementClosed (shores H) := by
  intro A hA
  obtain ⟨⟨c, b⟩, _, rfl⟩ := Finset.mem_image.mp hA
  rw [shore_compl]
  exact Finset.mem_image.mpr ⟨(c, !b), Finset.mem_univ _, rfl⟩

theorem compatible_shores (H : X → C → Bool) (hH : Compatible H) :
    SplitCompatible (shores H) := by
  intro A hA B hB
  obtain ⟨⟨c, u⟩, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨⟨d, v⟩, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨a, b, hab⟩ := hH c d
  by_cases hau : a = u
  · by_cases hbv : b = v
    · left
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hab x ⟨(mem_shore _ _ _ _).mp hx |>.trans hau.symm,
        (mem_shore _ _ _ _).mp hy |>.trans hbv.symm⟩
    · right; left
      intro x hx
      apply (mem_shore _ _ _ _).mpr
      have hxc : H x c = a := ((mem_shore _ _ _ _).mp hx).trans hau.symm
      have hxd : H x d ≠ b := fun h => hab x ⟨hxc, h⟩
      cases h : H x d <;> cases b <;> cases v <;> simp_all
  · by_cases hbv : b = v
    · right; right; left
      intro x hx
      apply (mem_shore _ _ _ _).mpr
      have hxd : H x d = b := ((mem_shore _ _ _ _).mp hx).trans hbv.symm
      have hxc : H x c ≠ a := fun h => hab x ⟨h, hxd⟩
      cases h : H x c <;> cases a <;> cases u <;> simp_all
    · right; right; right
      apply Finset.eq_univ_of_forall
      intro x
      rw [Finset.mem_union, mem_shore, mem_shore]
      by_contra hx
      have hu' : H x c ≠ u := fun he => hx (Or.inl he)
      have hv' : H x d ≠ v := fun he => hx (Or.inr he)
      have force (z a b : Bool) (ha : a ≠ b) (hz : z ≠ b) : z = a := by
        cases z <;> cases a <;> cases b <;> simp_all
      exact hab x ⟨force _ _ _ hau hu', force _ _ _ hbv hv'⟩

omit [Fintype X] [DecidableEq X] in
theorem contains_minimal (F : Finset (Finset X)) {A : Finset X} (hA : A ∈ F) :
    ∃ B, IsMinimalShore F B ∧ B ⊆ A := by
  classical
  have aux : ∀ k, ∀ A : Finset X, A.card = k → A ∈ F →
      ∃ B, IsMinimalShore F B ∧ B ⊆ A := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A hcard hmem
      by_cases hmin : IsMinimalShore F A
      · exact ⟨A, hmin, Finset.Subset.refl _⟩
      · have hex : ∃ B ∈ F, B ⊆ A ∧ ¬A ⊆ B := by
          have hn : ¬∀ B ∈ F, B ⊆ A → A ⊆ B := fun h => hmin ⟨hmem, h⟩
          push Not at hn
          exact hn
        obtain ⟨B, hBF, hBA, hAB⟩ := hex
        have hlt : B.card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hBA, ?_⟩
          rintro rfl
          exact hAB (Finset.Subset.refl _)
        obtain ⟨D, hD, hDB⟩ := ih B.card hlt B rfl hBF
        exact ⟨D, hD, hDB.trans hBA⟩
  exact aux A.card A rfl hA

theorem minimal_shores_disjoint (F : Finset (Finset X))
    (hcomp : SplitCompatible F) (hclosed : ComplementClosed F)
    {A B : Finset X} (hA : IsMinimalShore F A) (hB : IsMinimalShore F B)
    (hne : A ≠ B) : Disjoint A B := by
  rcases hcomp A hA.1 B hB.1 with hd | hab | hba | hu
  · exact hd
  · exact False.elim (hne (Finset.Subset.antisymm hab (hB.2 A hA.1 hab)))
  · exact False.elim (hne (Finset.Subset.antisymm (hA.2 B hB.1 hba) hba))
  · have hsub : Bᶜ ⊆ A := by
      intro x hx
      have hxB : x ∉ B := Finset.mem_compl.mp hx
      have hxU : x ∈ A ∪ B := hu.symm ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxU).resolve_right hxB
    have hrev := hA.2 Bᶜ (hclosed B hB.1) hsub
    exact Finset.disjoint_left.mpr (fun x hxA hxB => Finset.mem_compl.mp (hrev hxA) hxB)

theorem witness_packing (F : Finset (Finset X)) (s : ℕ)
    (hcomp : SplitCompatible F) (hclosed : ComplementClosed F)
    (hsize : ∀ A ∈ F, s ≤ A.card) :
    s * (minimalShoreFamily F).card ≤ Fintype.card X := by
  classical
  let W := minimalShoreFamily F
  have hd : (W : Set (Finset X)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact minimal_shores_disjoint F hcomp hclosed
      (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2 hne
  calc
    s * W.card = ∑ _A ∈ W, s := by simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ W, A.card := Finset.sum_le_sum (fun A hA =>
      hsize A (Finset.mem_filter.mp hA).1)
    _ = (W.biUnion id).card := (Finset.card_biUnion hd).symm
    _ ≤ Fintype.card X := Finset.card_le_univ _

theorem matrix_witness_packing (H : X → C → Bool) (hH : Compatible H)
    (s : ℕ) (hbal : Balanced H s) :
    s * (minimalShoreFamily (shores H)).card ≤ Fintype.card X := by
  apply witness_packing _ s (compatible_shores H hH) (shores_complement_closed H)
  intro A hA
  obtain ⟨⟨c, b⟩, _, rfl⟩ := Finset.mem_image.mp hA
  exact hbal c b

theorem hitting_witnesses_gives_homozygotes {n m : ℕ} (H : Matrix n m)
    (hhit : ∀ A ∈ minimalShoreFamily (shores H), Hit A) : BothHomozygotes H := by
  classical
  intro c b
  have hmem : shore H c b ∈ shores H :=
    Finset.mem_image.mpr ⟨(c, b), Finset.mem_univ _, rfl⟩
  obtain ⟨A, hA, hsub⟩ := contains_minimal (shores H) hmem
  obtain ⟨i, hi0, hi1⟩ := hhit A (Finset.mem_filter.mpr ⟨hA.1, hA⟩)
  exact ⟨i, (mem_shore _ _ _ _).mp (hsub hi0), (mem_shore _ _ _ _).mp (hsub hi1)⟩

end FrequencyUniqueness
