import SymmetricMean.Defs

noncomputable section
namespace SymmetricMean
open Finset

lemma compatible_same_card {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Compatible A B) (hc : A.card = B.card) : A = B ∨ Disjoint A B := by
  rcases h with h | h | h
  · exact Or.inl (Finset.eq_of_subset_of_card_le h hc.ge)
  · exact Or.inl (Finset.eq_of_subset_of_card_le h hc.le).symm
  · exact Or.inr h

lemma orbit_eq_of_overlap (bs : List ℕ) {S : Finset (Leaves bs)}
    (hS : OrbitCompatible bs S) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g)
    {x : Leaves bs} (hx : x ∈ S) (hxg : x ∈ S.image g) : S.image g = S := by
  have hc : S.card = (S.image g).card := (Finset.card_image_of_injective S g.injective).symm
  rcases compatible_same_card (hS g hg) hc with h | h
  · exact h.symm
  · exact False.elim ((Finset.disjoint_left.mp h) hx hxg)

lemma isAuto_id (bs : List ℕ) : IsAuto bs (Equiv.refl _) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ => ih, fun _ => rfl⟩

lemma isAuto_prod (b : ℕ) (bs : List ℕ) (p : Equiv.Perm (Fin b))
    (e : Equiv.Perm (Leaves bs)) (he : IsAuto bs e) :
    IsAuto (b :: bs) (Equiv.prodCongr p e) := by
  exact ⟨p, fun _ => e, fun _ => he, fun _ => rfl⟩

lemma isAuto_row (b : ℕ) (bs : List ℕ) (i : Fin b)
    (e : Equiv.Perm (Leaves bs)) (he : IsAuto bs e) :
    IsAuto (b :: bs) (rowPerm i e) := by
  classical
  refine ⟨Equiv.refl _, fun j => if j = i then e else Equiv.refl _, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · simpa only [ite_eq_left h] using he
    · simpa only [ite_eq_right h] using isAuto_id bs
  · rintro ⟨j, x⟩
    change (j, if j = i then e x else x) = (j, (if j = i then e else Equiv.refl _) x)
    by_cases h : j = i <;> simp [h]

/-- The actual wreath action is transitive, even without positivity assumptions. -/
theorem auto_transitive (bs : List ℕ) (x y : Leaves bs) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ g x = y := by
  induction bs with
  | nil =>
    have equal : x = y := @Subsingleton.elim Unit inferInstance x y
    exact ⟨Equiv.refl _, trivial, equal⟩
  | cons b bs ih =>
    obtain ⟨e, he, hxy⟩ := ih x.2 y.2
    refine ⟨Equiv.prodCongr (Equiv.swap x.1 y.1) e, isAuto_prod b bs _ _ he, ?_⟩
    apply Prod.ext
    · exact Equiv.swap_apply_left x.1 y.1
    · exact hxy

@[simp] lemma mem_sectionAt {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) (i : ι) (x : β) : x ∈ sectionAt S i ↔ (i, x) ∈ S := by
  simp only [sectionAt, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨j,y⟩, ⟨hS, hji⟩, hyx⟩
    simp only at hji hyx
    subst j; subst y; exact hS
  · intro h; exact ⟨(i,x), ⟨h,rfl⟩,rfl⟩

lemma mem_occupied {ι β : Type*} [DecidableEq ι] (S : Finset (ι × β)) (i : ι) :
    i ∈ occupied S ↔ ∃ x, (i,x) ∈ S := by
  simp only [occupied, Finset.mem_image]
  constructor
  · rintro ⟨⟨j,x⟩, h, e⟩; simp only at e; subst j; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨(i,x),h,rfl⟩

lemma equal_of_image_mem {α : Type*} [DecidableEq α] (S : Finset α)
    (g : Equiv.Perm α) (h : S.image g = S) {x : α} (hx : x ∈ S) : g x ∈ S := by
  rw [← h]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

lemma unique_min_fixed {X : Type*} (F : X → ℝ) (m : X) (hm : UniqueMin F m)
    (g : X → X) (hg : ∀ x, F (g x) = F x) : g m = m := by
  exact hm.2 (g m) (hg m)

end SymmetricMean
