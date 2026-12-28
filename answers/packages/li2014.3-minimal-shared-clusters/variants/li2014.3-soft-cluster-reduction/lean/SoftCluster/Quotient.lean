import SoftCluster.Exchange
import SoftCluster.QuotientDefs

/-! Literal contraction of a minimal cluster to one taxon. All bridges are
proved on finite sets; there is no assumed graph-to-event representation.
Source-reviewed proof draft only: compilation is not claimed. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α] [Fintype α]

@[simp] theorem collapse_eq_none (A : Finset α) (x : α) :
    collapse A x = none ↔ x ∈ A := by
  by_cases hx : x ∈ A <;> simp [collapse, hx]

@[simp] theorem collapse_outside (A : Finset α) (x : {x : α // x ∉ A}) :
    collapse A x.val = some x := by
  simp [collapse, x.property]

theorem collapse_equal {A : Finset α} {x y : α}
    (h : collapse A x = collapse A y) :
    (x ∈ A ∧ y ∈ A) ∨ x = y := by
  by_cases hx : x ∈ A
  · left
    refine ⟨hx, (collapse_eq_none A y).mp ?_⟩
    rw [← h]
    exact (collapse_eq_none A x).mpr hx
  · by_cases hy : y ∈ A
    · have hh := h
      simp [collapse, hx, hy] at hh
    · right
      have hs : (⟨x, hx⟩ : {z : α // z ∉ A}) = ⟨y, hy⟩ :=
        Option.some.inj (by simpa [collapse, hx, hy] using h)
      exact congrArg Subtype.val hs

theorem collapse_surjective (A : Finset α) (hA : A.Nonempty) :
    Function.Surjective (collapse A) := by
  intro q
  cases q with
  | none =>
      obtain ⟨x, hx⟩ := hA
      exact ⟨x, (collapse_eq_none A x).mpr hx⟩
  | some x => exact ⟨x.val, collapse_outside A x⟩

@[simp] theorem mem_pull (A : Finset α) (B : Finset (Quotient A)) (x : α) :
    x ∈ pull A B ↔ collapse A x ∈ B := by
  simp [pull]

@[simp] theorem push_singleton (A : Finset α) (x : α) :
    push A {x} = {collapse A x} := by
  simp [push]

@[simp] theorem pull_univ (A : Finset α) : pull A Finset.univ = Finset.univ := by
  ext x; simp

@[simp] theorem pull_none (A : Finset α) : pull A {none} = A := by
  ext x; simp

theorem push_nonempty (A : Finset α) {C : Finset α} (hC : C.Nonempty) :
    (push A C).Nonempty := by
  obtain ⟨x, hx⟩ := hC
  exact ⟨collapse A x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

theorem push_pull (A : Finset α) (hA : A.Nonempty)
    (B : Finset (Quotient A)) : push A (pull A B) = B := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact (mem_pull A B x).mp hx
  · intro hq
    obtain ⟨x, rfl⟩ := collapse_surjective A hA q
    exact Finset.mem_image.mpr ⟨x, (mem_pull A B x).mpr hq, rfl⟩

theorem pull_injective (A : Finset α) (hA : A.Nonempty) :
    Function.Injective (pull A) := by
  intro B C h
  have hh := congrArg (push A) h
  simpa only [push_pull A hA] using hh

theorem push_univ (A : Finset α) (hA : A.Nonempty) :
    push A Finset.univ = Finset.univ := by
  simpa only [pull_univ] using push_pull A hA Finset.univ

theorem pull_nonempty (A : Finset α) (hA : A.Nonempty)
    {B : Finset (Quotient A)} (hB : B.Nonempty) : (pull A B).Nonempty := by
  obtain ⟨q, hq⟩ := hB
  obtain ⟨x, rfl⟩ := collapse_surjective A hA q
  exact ⟨x, (mem_pull A B x).mpr hq⟩

theorem saturated_pull (A : Finset α) (B : Finset (Quotient A)) :
    Saturated A (pull A B) := by
  by_cases hn : none ∈ B
  · left
    intro x hx
    apply (mem_pull A B x).mpr
    rwa [(collapse_eq_none A x).mpr hx]
  · right
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have hm := (mem_pull A B x).mp hp
    rw [(collapse_eq_none A x).mpr hx] at hm
    exact hn hm

theorem pull_push_of_saturated (A C : Finset α) (hs : Saturated A C) :
    pull A (push A C) = C := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ((mem_pull A (push A C) x).mp hx)
    rcases collapse_equal he with ⟨hyA, hxA⟩ | hyx
    · rcases hs with hAC | hd
      · exact hAC hxA
      · exact False.elim (Finset.disjoint_left.mp hd hyA hy)
    · simpa only [hyx] using hy
  · intro hx
    exact (mem_pull A (push A C) x).mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem push_of_subset_block (A C : Finset α) (hsub : C ⊆ A)
    (hC : C.Nonempty) : push A C = {none} := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_singleton]
    exact (collapse_eq_none A x).mpr (hsub hx)
  · intro hq
    have he := Finset.mem_singleton.mp hq
    subst q
    obtain ⟨x, hx⟩ := hC
    exact Finset.mem_image.mpr ⟨x, hx, (collapse_eq_none A x).mpr (hsub hx)⟩

theorem pull_singleton_outside (A : Finset α) (x : {x : α // x ∉ A}) :
    pull A {some x} = {x.val} := by
  ext y
  constructor
  · intro hy
    have he : collapse A y = collapse A x.val := by
      simpa only [collapse_outside, Finset.mem_singleton] using
        ((mem_pull A {some x} y).mp hy)
    rcases collapse_equal he with h | h
    · exact False.elim (x.property h.2)
    · simpa only [Finset.mem_singleton] using h
  · intro hy
    have he := Finset.mem_singleton.mp hy
    subst y
    simp

theorem pull_compatible (A : Finset α) {B C : Finset (Quotient A)}
    (h : Compatible B C) : Compatible (pull A B) (pull A C) := by
  rcases h with h | h | h
  · left
    intro x hx
    exact (mem_pull A C x).mpr (h ((mem_pull A B x).mp hx))
  · right; left
    intro x hx
    exact (mem_pull A B x).mpr (h ((mem_pull A C x).mp hx))
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp h ((mem_pull A B x).mp hx)
      ((mem_pull A C x).mp hy)

theorem compatible_pull_iff (A : Finset α) (hA : A.Nonempty)
    (B C : Finset (Quotient A)) :
    Compatible (pull A B) (pull A C) ↔ Compatible B C := by
  constructor
  · intro h
    rcases h with h | h | h
    · left
      intro q hq
      obtain ⟨x, rfl⟩ := collapse_surjective A hA q
      exact (mem_pull A C x).mp (h ((mem_pull A B x).mpr hq))
    · right; left
      intro q hq
      obtain ⟨x, rfl⟩ := collapse_surjective A hA q
      exact (mem_pull A B x).mp (h ((mem_pull A C x).mpr hq))
    · right; right
      apply Finset.disjoint_left.mpr
      intro q hq hr
      obtain ⟨x, rfl⟩ := collapse_surjective A hA q
      exact Finset.disjoint_left.mp h ((mem_pull A B x).mpr hq)
        ((mem_pull A C x).mpr hr)
  · exact pull_compatible A

theorem compatible_pull_subset_block (A C : Finset α) (hC : C ⊆ A)
    (B : Finset (Quotient A)) : Compatible (pull A B) C := by
  rcases saturated_pull A B with h | h
  · exact Or.inr (Or.inl (hC.trans h))
  · right; right
    exact Finset.disjoint_left.mpr (by
      intro x hx hy
      exact Finset.disjoint_left.mp h (hC hy) hx)

theorem compatible_push_pull (A : Finset α) (hA : A.Nonempty)
    (B : Finset (Quotient A)) (C : Finset α) (hC : Compatible A C) :
    Compatible B (push A C) ↔ Compatible (pull A B) C := by
  rcases hC with hAC | hCA | hd
  · have he := pull_push_of_saturated A C (Or.inl hAC)
    simpa only [he] using (compatible_pull_iff A hA B (push A C)).symm
  · have hr := compatible_pull_subset_block A C hCA B
    have hl : Compatible B (push A C) := by
      by_cases hne : C.Nonempty
      · rw [push_of_subset_block A C hCA hne]
        exact compatible_symm (compatible_singleton none B)
      · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [he]
        right; left
        simp [push]
    exact ⟨fun _ => hr, fun _ => hl⟩
  · have he := pull_push_of_saturated A C (Or.inr hd)
    simpa only [he] using (compatible_pull_iff A hA B (push A C)).symm

/-- Quotient stability is exactly stability of the saturated inverse image. -/
theorem stable_quotient_iff (F : Finset (Finset α)) (A : Finset α)
    (hA : A.Nonempty) (hstable : Stable F A) (B : Finset (Quotient A)) :
    Stable (quotientFamily A F) B ↔ Stable F (pull A B) := by
  constructor
  · intro h C hC
    apply (compatible_push_pull A hA B C (hstable C hC)).mp
    exact h (push A C) (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
  · intro h D hD
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
    exact (compatible_push_pull A hA B C (hstable C hC)).mpr (h C hC)

theorem compatible_block_classification {A C : Finset α} (h : Compatible A C) :
    C ⊆ A ∨ Saturated A C := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem project_admissible (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : A.Nonempty) (hstable : Stable F A) (hmem : A ∈ H) :
    Admissible (quotientFamily A F) (projectHierarchy A H) := by
  have hn : ∀ C ∈ H, C.Nonempty := by
    intro C hC
    exact Finset.nonempty_iff_ne_empty.mpr (by
      intro he; exact hH.2.1 (he ▸ hC))
  have hc : ∀ C ∈ H, C ⊆ A ∨ Saturated A C := by
    intro C hC
    exact compatible_block_classification (hH.1.1 A hmem C hC)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro B hB C hC
    obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
    rcases hc B0 hB0 with hb | hb
    · rw [push_of_subset_block A B0 hb (hn B0 hB0)]
      exact compatible_singleton none _
    · rcases hc C0 hC0 with hc' | hc'
      · rw [push_of_subset_block A C0 hc' (hn C0 hC0)]
        exact compatible_symm (compatible_singleton none _)
      · apply (compatible_pull_iff A hA _ _).mp
        rw [pull_push_of_saturated A B0 hb, pull_push_of_saturated A C0 hc']
        exact hH.1.1 B0 hB0 C0 hC0
  · have hi : push A Finset.univ ∈ projectHierarchy A H :=
      Finset.mem_image.mpr ⟨Finset.univ, hH.1.2.1, rfl⟩
    simpa only [push_univ A hA] using hi
  · intro q
    obtain ⟨x, rfl⟩ := collapse_surjective A hA q
    have hi : push A {x} ∈ projectHierarchy A H :=
      Finset.mem_image.mpr ⟨{x}, hH.1.2.2 x, rfl⟩
    simpa only [push_singleton] using hi
  · intro he
    obtain ⟨C, hC, hce⟩ := Finset.mem_image.mp he
    have hp := push_nonempty A (hn C hC)
    rw [hce] at hp
    simpa using hp
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    rcases hc C hC with hsub | hsat
    · rw [push_of_subset_block A C hsub (hn C hC)]
      exact stable_singleton _ none
    · apply (stable_quotient_iff F A hA hstable (push A C)).mpr
      rw [pull_push_of_saturated A C hsat]
      exact hH.2.2 C hC

/-- The image of an input tree is again a tree hierarchy when the contracted
set is a soft cluster. It need not already be a node of the input tree. -/
theorem contracted_input_hierarchy (H : Finset (Finset α)) (hH : FullHierarchy H)
    (hempty : ∅ ∉ H) (A : Finset α) (hA : A.Nonempty) (hstable : Stable H A) :
    FullHierarchy (projectHierarchy A H) ∧ ∅ ∉ projectHierarchy A H := by
  have hadm : Admissible H (insert A H) := by
    refine ⟨⟨?_, Finset.mem_insert_of_mem hH.2.1,
      fun x => Finset.mem_insert_of_mem (hH.2.2 x)⟩, ?_, ?_⟩
    · intro B hB C hC
      rcases Finset.mem_insert.mp hB with hBA | hB
      · subst B
        rcases Finset.mem_insert.mp hC with hCA | hC
        · subst C
          exact compatible_refl A
        · exact hstable C hC
      · rcases Finset.mem_insert.mp hC with hCA | hC
        · subst C
          exact compatible_symm (hstable B hB)
        · exact hH.1 B hB C hC
    · intro he
      rcases Finset.mem_insert.mp he with he | he
      · exact (Finset.nonempty_iff_ne_empty.mp hA) he.symm
      · exact hempty he
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hstable
      · exact fun C hC => hH.1 B hB C hC
  have hp := project_admissible H (insert A H) hadm A hA hstable
    (Finset.mem_insert_self _ _)
  have hnone : ({none} : Finset (Quotient A)) ∈ projectHierarchy A H := by
    obtain ⟨x, hx⟩ := hA
    have hi : push A {x} ∈ projectHierarchy A H :=
      Finset.mem_image.mpr ⟨{x}, hH.2.2 x, rfl⟩
    simpa only [push_singleton, (collapse_eq_none A x).mpr hx] using hi
  have he : projectHierarchy A (insert A H) = projectHierarchy A H := by
    unfold projectHierarchy
    rw [Finset.image_insert, push_of_subset_block A A (Finset.Subset.refl _) hA]
    exact Finset.insert_eq_of_mem hnone
  rw [he] at hp
  exact ⟨hp.1, hp.2.1⟩

theorem lift_admissible_core (F : Finset (Finset α)) (A : Finset α)
    (hA : A.Nonempty) (hstable : Stable F A)
    (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H := by
  have hn : ∀ B ∈ H, B.Nonempty := by
    intro B hB
    exact Finset.nonempty_iff_ne_empty.mpr (by
      intro he; exact hH.2.1 (he ▸ hB))
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro B hB C hC
      rcases Finset.mem_union.mp hB with hB | hB
      · obtain ⟨B0, hB0, rfl⟩ := Finset.mem_image.mp hB
        rcases Finset.mem_union.mp hC with hC | hC
        · obtain ⟨C0, hC0, rfl⟩ := Finset.mem_image.mp hC
          exact pull_compatible A (hH.1.1 B0 hB0 C0 hC0)
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
          exact compatible_symm (compatible_singleton x _)
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
        exact compatible_singleton x C
    · apply Finset.mem_union_left
      have hi : pull A Finset.univ ∈ H.image (pull A) :=
        Finset.mem_image.mpr ⟨Finset.univ, hH.1.2.1, rfl⟩
      simpa only [pull_univ] using hi
    · intro x
      by_cases hx : x ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      · apply Finset.mem_union_left
        have hi : pull A {some ⟨x, hx⟩} ∈ H.image (pull A) :=
          Finset.mem_image.mpr ⟨{some ⟨x, hx⟩}, hH.1.2.2 _, rfl⟩
        simpa only [pull_singleton_outside] using hi
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨B, hB, hbe⟩ := Finset.mem_image.mp he
        have hp := pull_nonempty A hA (hn B hB)
        rw [hbe] at hp
        simpa using hp
      · obtain ⟨x, _, hxe⟩ := Finset.mem_image.mp he
        simpa using hxe
    · intro C hC
      rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        exact (stable_quotient_iff F A hA hstable B).mp (hH.2.2 B hB)
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
        exact stable_singleton F x
  · apply Finset.mem_union_left
    have hi : pull A {none} ∈ H.image (pull A) :=
      Finset.mem_image.mpr ⟨{none}, hH.1.2.2 none, rfl⟩
    simpa only [pull_none] using hi

theorem lift_card (A : Finset α) (hsize : 2 ≤ A.card)
    (H : Finset (Finset (Quotient A))) :
    (liftHierarchy A H).card = H.card + A.card := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have himage : (H.image (pull A)).card = H.card :=
    Finset.card_image_of_injective H (pull_injective A hA)
  have hleaf : (leafFamily A).card = A.card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact Finset.singleton_inj.mp h
  have hd : Disjoint (H.image (pull A)) (leafFamily A) := by
    apply Finset.disjoint_left.mpr
    intro C hC hleafC
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hleafC
    have hxp : x ∈ pull A B := by rw [← he]; simp
    have hnone : none ∈ B := by
      have hh := (mem_pull A B x).mp hxp
      rwa [(collapse_eq_none A x).mpr hx] at hh
    have hsub : A ⊆ pull A B := by
      intro y hy
      apply (mem_pull A B y).mpr
      rwa [(collapse_eq_none A y).mpr hy]
    have hc := Finset.card_le_card hsub
    rw [← he] at hc
    simp only [Finset.card_singleton] at hc
    omega
  unfold liftHierarchy
  rw [Finset.card_union_of_disjoint hd, himage, hleaf]

/-- Every admissible quotient hierarchy lifts, and exactly |A| leaf/node
clusters are restored when A has at least two taxa. -/
theorem lift_admissible (F : Finset (Finset α)) (A : Finset α)
    (hA : MinimalNontrivial F A) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  have hn : A.Nonempty := Finset.card_pos.mp (by have := hA.2.1; omega)
  have hh := lift_admissible_core F A hn hA.1 H hH
  exact ⟨hh.1, hh.2, lift_card A hA.2.1 H⟩

theorem lift_project_eq (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    liftHierarchy A (projectHierarchy A H) = H := by
  have hn : ∀ C ∈ H, C.Nonempty := by
    intro C hC
    exact Finset.nonempty_iff_ne_empty.mpr (by
      intro he; exact hH.2.1 (he ▸ hC))
  have hc : ∀ C ∈ H, C ⊆ A ∨ Saturated A C := by
    intro C hC
    exact compatible_block_classification (hH.1.1 A hmem C hC)
  ext C
  constructor
  · intro hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      rcases hc D hD with hsub | hsat
      · rw [push_of_subset_block A D hsub (hn D hD), pull_none]
        exact hmem
      · rw [pull_push_of_saturated A D hsat]
        exact hD
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      exact hH.1.2.2 x
  · intro hC
    by_cases hsub : C ⊆ A
    · by_cases heq : C = A
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨push A C, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
        · exact pull_push_of_saturated A C (Or.inl (by simpa only [heq] using (Finset.Subset.refl A)))
      · have hsmall : C.card < 2 := by
          by_contra hlarge
          exact heq (hA.2.2 C (hH.2.2 C hC) (by omega) hsub)
        have hone : C.card = 1 := by
          have hp := Finset.card_pos.mpr (hn C hC)
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨x, ?_, hx.symm⟩
        apply hsub
        rw [hx]
        simp
    · have hsat : Saturated A C := (hc C hC).resolve_left hsub
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨push A C, ?_, pull_push_of_saturated A C hsat⟩
      exact Finset.mem_image.mpr ⟨C, hC, rfl⟩

/-- Contracting a minimal cluster preserves admissibility and removes
exactly |A| members of a full hierarchy (|A|-1 taxa and one internal node). -/
theorem quotient_admissible (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    Admissible (quotientFamily A F) (projectHierarchy A H) ∧
      H.card = (projectHierarchy A H).card + A.card := by
  have hn : A.Nonempty := Finset.card_pos.mp (by have := hA.2.1; omega)
  have hp := project_admissible F H hH A hn hA.1 hmem
  refine ⟨hp, ?_⟩
  have hh := lift_card A hA.2.1 (projectHierarchy A H)
  rwa [lift_project_eq F H hH A hA hmem] at hh

/-- The Option/subtype quotient has exactly n-|A|+1 taxa. -/
theorem quotient_card (A : Finset α) :
    Fintype.card (Quotient A) + A.card = Fintype.card α + 1 := by
  let e : {x : α // x ∉ A} ≃ ↥(Finset.univ \ A) :=
    { toFun := fun x => ⟨x.val, by simp [x.property]⟩
      invFun := fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have he : Fintype.card {x : α // x ∉ A} = (Finset.univ \ A).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hp : Fintype.card (Quotient A) = Fintype.card {x : α // x ∉ A} + 1 := by
    simp [Quotient]
  have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) A
  simp only [Finset.univ_inter, Finset.card_univ] at hs
  omega

theorem quotient_card_lt (A : Finset α) (hA : 2 ≤ A.card) :
    Fintype.card (Quotient A) < Fintype.card α := by
  have h := quotient_card A
  omega

end SoftCluster
