module

public import PendantClustering.Defs

@[expose] public section
namespace PendantClustering
open Finset
open scoped Classical BigOperators

theorem exposure_witness (X : Taxa) (H J : Hierarchy) (A B : Taxa)
    (_h : Models X H) (_j : Models X J) (_a : A ∈ H \ J) (b : B ∈ J)
    (ab : A ⊆ B) (least : ∀ C ∈ J, A ⊆ C → B ⊆ C) :
    B.card = A.card + 1 ↔ ∃ x ∉ A, insert x A ∈ J := by
  constructor
  · intro hcard
    have hne : B \ A ≠ ∅ := by
      intro h
      have hba : B ⊆ A := sdiff_eq_empty_iff_subset.mp h
      have hc := card_le_card hba
      omega
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hne
    rcases mem_sdiff.mp hx with ⟨hxB,hxA⟩
    refine ⟨x,hxA,?_⟩
    have hEq : insert x A = B := eq_of_subset_of_card_le (insert_subset hxB ab) (by
      rw [card_insert_of_notMem hxA, hcard])
    rwa [hEq]
  · rintro ⟨x,hx,hxJ⟩
    have hb := least (insert x A) hxJ (subset_insert _ _)
    have hUpper := card_le_card hb
    rw [card_insert_of_notMem hx] at hUpper
    have hne : A ≠ B := fun h => (mem_sdiff.mp _a).2 (h ▸ b)
    have hLower := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ab,hne⟩)
    omega

theorem mem_restrictCl {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    {Y A : Finset α} : A ∈ restrictCl H Y ↔ A.Nonempty ∧ ∃ B ∈ H, B ∩ Y = A := by
  rw [restrictCl, mem_erase, mem_image, ne_empty_iff_nonempty]

theorem restrictCl_trans {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    {S T : Finset α} (h : T ⊆ S) : restrictCl (restrictCl H S) T = restrictCl H T := by
  have hInt (B : Finset α) : B ∩ S ∩ T = B ∩ T := by
    rw [inter_assoc, inter_eq_right.mpr h]
  ext A
  constructor
  · intro ha
    obtain ⟨hna,C,hC,rfl⟩ := mem_restrictCl.mp ha
    obtain ⟨_,B,hB,rfl⟩ := mem_restrictCl.mp hC
    exact mem_restrictCl.mpr ⟨hna,B,hB,(hInt B).symm⟩
  · intro ha
    obtain ⟨hna,B,hB,rfl⟩ := mem_restrictCl.mp ha
    have hB' : B ∩ S ∈ restrictCl H S := by
      refine mem_restrictCl.mpr ⟨hna.mono ?_,B,hB,rfl⟩
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1, h (mem_inter.mp hx).2⟩
    exact mem_restrictCl.mpr ⟨hna,B ∩ S,hB',hInt B⟩

/-- Each discordant triple requires a cut in its literal connecting hull. -/
theorem cut_hits_hull (X : Taxa) (H J E F : Hierarchy) (Q : Taxa)
    (h : badTriple X H J Q) (af : agreement X H J E F) : (E ∩ hull H Q).Nonempty := by
  by_contra h0
  rcases h with ⟨hsub,hcard,hbad⟩
  have hQ : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hQ
  have hAll : Q ⊆ pieceAt X E x := by
    intro y hy
    refine mem_filter.mpr ⟨hsub hy, ?_⟩
    intro C hC
    have hit (a b : Nat) (ha : a ∈ Q) (hb : b ∈ Q) (ham : a ∈ C) (hbm : b ∉ C) : False := by
      apply h0
      have hcH : C ∈ H := mem_of_mem_erase (af.1 hC)
      have hcQ : (C ∩ Q).Nonempty := ⟨a, mem_inter.mpr ⟨ham,ha⟩⟩
      have hnsub : ¬Q ⊆ C := fun hs => hbm (hs hb)
      exact ⟨C, mem_inter.mpr ⟨hC, mem_filter.mpr ⟨hcH, hcQ, Or.inl hnsub⟩⟩⟩
    exact ⟨fun h => Classical.byContradiction (hit x y hx hy h),
      fun h => Classical.byContradiction (hit y x hy hx h)⟩
  have hp : pieceAt X E x ∈ forest X E := mem_image_of_mem _ (hsub hx)
  have hi := congrArg (fun A => restrictCl A Q) (af.2.2.2 _ hp)
  exact hbad (by simpa only [restrictCl_trans H hAll, restrictCl_trans J hAll] using hi)

theorem packing_le_hits (X : Taxa) (H J P V : Hierarchy)
    (p : packing X H J P) (hv : hits X H J V) : P.card ≤ V.card := by
  classical
  have h (Q : Taxa) (hq : Q ∈ P) : ∃ C, C ∈ V ∧ C ∈ hull H Q := by
    obtain ⟨C,hC⟩ := hv.2 Q (p.1 Q hq)
    exact ⟨C,mem_inter.mp hC⟩
  let f := fun Q => if hq : Q ∈ P then Classical.choose (h Q hq) else ∅
  have hf {Q : Taxa} (hq : Q ∈ P) : f Q ∈ V ∧ f Q ∈ hull H Q := by
    simpa only [f,dite_eq_left hq] using Classical.choose_spec (h Q hq)
  apply card_le_card_of_injOn f (fun _ hq => (hf hq).1)
  intro Q hq R hr he
  by_contra hn
  exact (disjoint_left.mp (p.2 Q hq R hr hn)) (hf hq).2 (he ▸ (hf hr).2)

theorem packing_bound (X : Taxa) (H J P E F : Hierarchy) (_h : Models X H) (_j : Models X J)
    (p : packing X H J P) (af : agreement X H J E F) : P.card ≤ E.card := by
  exact packing_le_hits X H J P E p
    ⟨af.1.trans (erase_subset _ _), fun Q hq => cut_hits_hull X H J E F Q hq af⟩

/-- A matched cut plus at most `ell` cuts in each slot gives the stated capacity. -/
theorem capacity_exclusion (X : Taxa) (H J P : Hierarchy) (C : Taxa) (ell : ℕ)
    (h : Models X H) (j : Models X J) (p : packing X H J P)
    (tooMany : 1 + (slots X H J C).card * ell < P.card) :
    ¬∃ E F : Hierarchy, agreement X H J E F ∧
      ∃ cuts : Taxa → Hierarchy, (∀ Q ∈ slots X H J C, (cuts Q).card ≤ ell) ∧
        E ⊆ insert C ((slots X H J C).biUnion cuts) := by
  rintro ⟨E,F,af,cuts,hc,he⟩
  have hl := packing_bound X H J P E F h j p af
  have hu : E.card ≤ (slots X H J C).card * ell + 1 := by
    calc
      _ ≤ (insert C ((slots X H J C).biUnion cuts)).card := card_le_card he
      _ ≤ ((slots X H J C).biUnion cuts).card + 1 := card_insert_le _ _
      _ ≤ (∑ Q ∈ slots X H J C, (cuts Q).card) + 1 := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ _ ∈ slots X H J C, ell) + 1 := Nat.add_le_add_right (sum_le_sum hc) _
      _ = _ := by simp
  omega

end PendantClustering
