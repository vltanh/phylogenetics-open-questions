import Mathlib

/-! Canonical definitions.  The independent challenge copies this file verbatim. -/
noncomputable section
namespace SymmetricMeanChallenge

/-- Leaves of the regular rooted tree with the given successive arities. -/
def Leaves : List ℕ → Type
  | [] => Unit
  | b :: bs => Fin b × Leaves bs

instance leavesFintype : (bs : List ℕ) → Fintype (Leaves bs)
  | [] => inferInstanceAs (Fintype Unit)
  | b :: bs => by
    letI := leavesFintype bs
    exact inferInstanceAs (Fintype (Fin b × Leaves bs))

instance leavesDecidableEq : (bs : List ℕ) → DecidableEq (Leaves bs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | b :: bs => by
    letI := leavesDecidableEq bs
    exact inferInstanceAs (DecidableEq (Fin b × Leaves bs))

/-- Rooted-clade compatibility, with empty sets harmless. -/
def Compatible {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A hierarchy is a pairwise compatible collection of clades. -/
def Hierarchy {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

/-- All recursive tree automorphisms, represented as literal leaf permutations. -/
def IsAuto : (bs : List ℕ) → Equiv.Perm (Leaves bs) → Prop
  | [], _ => True
  | b :: bs, g => ∃ p : Equiv.Perm (Fin b),
      ∃ e : Fin b → Equiv.Perm (Leaves bs),
        (∀ i, IsAuto bs (e i)) ∧ ∀ x, g x = (p x.1, e x.1 x.2)

/-- A nonempty rooted clade of the source regular tree (including leaves/root). -/
def Cylinder : (bs : List ℕ) → Finset (Leaves bs) → Prop
  | [], S => S = Finset.univ
  | b :: bs, S => S = Finset.univ ∨ ∃ i : Fin b,
      ∃ A : Finset (Leaves bs), Cylinder bs A ∧ S = A.image (fun x => (i, x))

/-- Each relabeling of S is compatible with S. -/
def OrbitCompatible (bs : List ℕ) (S : Finset (Leaves bs)) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → Compatible S (S.image g)

/-- Invariance of the actual clade collection under all source automorphisms. -/
def InvariantHierarchy (bs : List ℕ) (H : Finset (Finset (Leaves bs))) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S ∈ H, S.image g ∈ H

/-- Apply a suffix permutation only in one root child. -/
def rowPerm {ι β : Type*} [DecidableEq ι] (i : ι) (e : Equiv.Perm β) :
    Equiv.Perm (ι × β) where
  toFun x := (x.1, if x.1 = i then e x.2 else x.2)
  invFun x := (x.1, if x.1 = i then e.symm x.2 else x.2)
  left_inv := by rintro ⟨j, x⟩; by_cases h : j = i <;> simp [h]
  right_inv := by rintro ⟨j, x⟩; by_cases h : j = i <;> simp [h]

@[simp] lemma rowPerm_apply {ι β : Type*} [DecidableEq ι] (i : ι)
    (e : Equiv.Perm β) (x : ι × β) :
    rowPerm i e x = (x.1, if x.1 = i then e x.2 else x.2) := rfl

/-- The occupied leaves in root child i. -/
def sectionAt {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) (i : ι) : Finset β :=
  (S.filter (fun x => x.1 = i)).image Prod.snd

/-- The occupied root children. -/
def occupied {ι β : Type*} [DecidableEq ι] (S : Finset (ι × β)) : Finset ι :=
  S.image Prod.fst

/-- All source clades: a finite set, useful as a permitted-support certificate. -/
def sourceClades (bs : List ℕ) : Finset (Finset (Leaves bs)) :=
  by classical exact Finset.univ.filter (Cylinder bs)

/-- A unique global minimizer, with no geometric existence hidden in the definition. -/
def UniqueMin {X : Type*} (F : X → ℝ) (m : X) : Prop :=
  (∀ x, F m ≤ F x) ∧ (∀ x, F x = F m → x = m)

/-- A weighted clade tree: positive coordinates have compatible support. -/
structure CladeTree (α : Type*) [Fintype α] [DecidableEq α] where
  length : Finset α → ℝ
  nonnegative : ∀ S, 0 ≤ length S
  empty_zero : length ∅ = 0
  compatible : ∀ A B, 0 < length A → 0 < length B → Compatible A B

def support {α : Type*} [Fintype α] [DecidableEq α] (T : CladeTree α) :
    Finset (Finset α) := by classical exact Finset.univ.filter (fun S => 0 < T.length S)

/-- Coordinate invariance of one actual tree. -/
def FixedTree (bs : List ℕ) (T : CladeTree (Leaves bs)) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S, T.length (S.image g) = T.length S

lemma compatible_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S T : Finset α} (h : Compatible S T) (f : α → β) (hf : Function.Injective f) :
    Compatible (S.image f) (T.image f) := by
  rcases h with h | h | h
  · exact Or.inl (Finset.image_subset_image h)
  · exact Or.inr (Or.inl (Finset.image_subset_image h))
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,hux⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hy
    have huv : u = v := hf (hux.trans hvx.symm)
    subst v
    exact Finset.disjoint_left.mp h hu hv


/-- Relabel by pulling the clade coordinates back along an actual leaf permutation. -/
def relabel {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (T : CladeTree α) : CladeTree α where
  length S := T.length (S.image g.symm)
  nonnegative S := T.nonnegative _
  empty_zero := by simp [T.empty_zero]
  compatible A B hA hB := by
    have h := compatible_image (T.compatible _ _ hA hB) g g.injective
    have identity : (⇑g ∘ ⇑g.symm) = id := funext g.apply_symm_apply
    simpa only [Finset.image_image, identity, Finset.image_id] using h

@[simp] lemma relabel_image_length {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (T : CladeTree α) (S : Finset α) :
    (relabel g T).length (S.image g) = T.length S := by
  have identity : (⇑g.symm ∘ ⇑g) = id := funext g.symm_apply_apply
  simp [relabel,Finset.image_image,identity]


end SymmetricMeanChallenge

namespace SymmetricMeanChallenge
/-- Source clades at exactly one depth; depth zero is the full leaf set. -/
def AtLevel : (bs : List ℕ) → ℕ → Finset (Leaves bs) → Prop
  | _, 0, S => S = Finset.univ
  | [], _ + 1, _ => False
  | b :: bs, d + 1, S => ∃ i : Fin b, ∃ A : Finset (Leaves bs),
      AtLevel bs d A ∧ S = A.image (fun x => (i,x))
end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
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

end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
open Finset

lemma full_row_of_other (b : ℕ) (bs : List ℕ) {S : Finset (Leaves (b :: bs))}
    (hS : OrbitCompatible (b :: bs) S) {i j : Fin b} (hij : i ≠ j)
    {x z : Leaves bs} (hix : (i,x) ∈ S) (hjz : (j,z) ∈ S) :
    ∀ y : Leaves bs, (i,y) ∈ S := by
  classical
  intro y
  obtain ⟨e, he, hxy⟩ := auto_transitive bs x y
  let g : Equiv.Perm (Leaves (b :: bs)) := rowPerm i e
  have hg : IsAuto (b :: bs) g := isAuto_row b bs i e he
  have hfix : g (j,z) = (j,z) := by
    change (j, if j = i then e z else z) = (j,z)
    rw [ite_eq_right (Ne.symm hij)]
  have hov : (j,z) ∈ S.image g := Finset.mem_image.mpr ⟨(j,z),hjz,hfix⟩
  have hEq := orbit_eq_of_overlap (b :: bs) hS g hg hjz hov
  have hh := equal_of_image_mem S g hEq hix
  have move : g (i,x) = (i,y) := by
    change (i, if i = i then e x else x) = (i,y)
    simp [hxy]
  rwa [move] at hh

/-- A clade meeting two root children must be the complete leaf set. -/
theorem full_of_two_rows (b : ℕ) (bs : List ℕ) {S : Finset (Leaves (b :: bs))}
    (hS : OrbitCompatible (b :: bs) S) {i j : Fin b} (hij : i ≠ j)
    {x z : Leaves bs} (hix : (i,x) ∈ S) (hjz : (j,z) ∈ S) : S = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  rintro ⟨k,y⟩
  by_cases hkj : k = j
  · subst k
    exact full_row_of_other b bs hS (Ne.symm hij) hjz hix y
  · have hiy : (i,y) ∈ S := full_row_of_other b bs hS hij hix hjz y
    let p : Equiv.Perm (Fin b) := Equiv.swap i k
    let g : Equiv.Perm (Leaves (b :: bs)) := Equiv.prodCongr p (Equiv.refl _)
    have hg : IsAuto (b :: bs) g := isAuto_prod b bs p _ (isAuto_id bs)
    have hfix : g (j,z) = (j,z) := by
      change (Equiv.swap i k j, z) = (j, z)
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj)]
    have hov : (j,z) ∈ S.image g := Finset.mem_image.mpr ⟨(j,z),hjz,hfix⟩
    have hEq := orbit_eq_of_overlap (b :: bs) hS g hg hjz hov
    have hh := equal_of_image_mem S g hEq hiy
    change (Equiv.swap i k i, y) ∈ S at hh
    rw [Equiv.swap_apply_left] at hh
    exact hh

lemma compatible_sections {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    {S T : Finset (ι × β)} (h : Compatible S T) (i : ι) :
    Compatible (sectionAt S i) (sectionAt T i) := by
  rcases h with h | h | h
  · left; intro x hx; exact (mem_sectionAt T i x).mpr (h ((mem_sectionAt S i x).mp hx))
  · right; left; intro x hx
    exact (mem_sectionAt S i x).mpr (h ((mem_sectionAt T i x).mp hx))
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp h) ((mem_sectionAt S i x).mp hx)
      ((mem_sectionAt T i x).mp hy)

lemma section_image_row {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) (i : ι) (e : Equiv.Perm β) :
    sectionAt (S.image (rowPerm i e)) i = (sectionAt S i).image e := by
  classical
  ext y
  simp only [mem_sectionAt, Finset.mem_image]
  constructor
  · rintro ⟨⟨j,x⟩, hx, h⟩
    have hji : j = i := congrArg Prod.fst h
    subst j
    have hxy : e x = y := by simpa [rowPerm] using congrArg Prod.snd h
    exact ⟨x,hx,hxy⟩
  · rintro ⟨x,hx,hxy⟩
    refine ⟨(i,x),hx,?_⟩
    simp [hxy]

lemma section_orbit_compatible (b : ℕ) (bs : List ℕ)
    {S : Finset (Leaves (b :: bs))} (hS : OrbitCompatible (b :: bs) S) (i : Fin b) :
    OrbitCompatible bs (sectionAt S i) := by
  intro e he
  have h := compatible_sections (ι := Fin b) (β := Leaves bs) (hS (rowPerm i e) (isAuto_row b bs i e he)) i
  have heq := section_image_row (ι := Fin b) (β := Leaves bs) S i e
  exact heq ▸ h

/-- Main combinatorial theorem, for every finite sequence of branching factors. -/
theorem orbit_clade_is_cylinder (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) (hS : OrbitCompatible bs S) : Cylinder bs S := by
  classical
  induction bs with
  | nil =>
    change S = Finset.univ
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,hy⟩ := hne
    have same : x = y := @Subsingleton.elim Unit inferInstance x y
    simpa only [same] using hy
  | cons b bs ih =>
    obtain ⟨⟨i,x⟩,hix⟩ := hne
    by_cases htwo : ∃ j : Fin b, ∃ y : Leaves bs, j ≠ i ∧ (j,y) ∈ S
    · obtain ⟨j,y,hji,hjy⟩ := htwo
      exact Or.inl (full_of_two_rows b bs hS (Ne.symm hji) hix hjy)
    · right
      refine ⟨i,sectionAt S i,?_,?_⟩
      · exact ih (sectionAt S i) ⟨x,(mem_sectionAt S i x).mpr hix⟩
          (section_orbit_compatible b bs hS i)
      · ext v
        constructor
        · intro hv
          have hvi : v.1 = i := by
            by_contra hn
            exact htwo ⟨v.1,v.2,hn,hv⟩
          refine Finset.mem_image.mpr ⟨v.2,?_,?_⟩
          · apply (mem_sectionAt S i v.2).mpr
            rcases v with ⟨j, z⟩
            change j = i at hvi
            subst j
            exact hv
          · exact Prod.ext hvi.symm rfl
        · rintro hv
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
          exact (mem_sectionAt S i y).mp hy

/-- Every nonempty clade of an invariant hierarchy is already a source clade. -/
theorem invariant_hierarchy_refines (bs : List ℕ)
    (H : Finset (Finset (Leaves bs))) (hlam : Hierarchy H)
    (hinv : InvariantHierarchy bs H) :
    ∀ S ∈ H, S.Nonempty → S ∈ sourceClades bs := by
  classical
  intro S hS hne
  unfold sourceClades
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, orbit_clade_is_cylinder bs S hne ?_⟩
  intro g hg
  exact hlam S hS (S.image g) (hinv g hg S hS)

/-- Hence no positive coordinate of a fixed weighted clade tree is extraneous. -/
theorem fixed_tree_refines (bs : List ℕ) (T : CladeTree (Leaves bs))
    (hfix : FixedTree bs T) : ∀ S, 0 < T.length S → Cylinder bs S := by
  classical
  intro S hpos
  apply orbit_clade_is_cylinder bs S
  · by_contra hn
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [he,T.empty_zero] using hpos
  · intro g hg
    exact T.compatible S (S.image g) hpos (by rwa [hfix g hg S])

end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
open Finset

/-- The actual prefix cylinders form a hierarchy. -/
theorem cylinders_compatible (bs : List ℕ) (S T : Finset (Leaves bs))
    (hS : Cylinder bs S) (hT : Cylinder bs T) : Compatible S T := by
  classical
  induction bs with
  | nil =>
    change S = Finset.univ at hS
    change T = Finset.univ at hT
    exact Or.inl (by rw [hS,hT])
  | cons b bs ih =>
    rcases hS with rfl | ⟨i,A,hA,rfl⟩
    · exact Or.inr (Or.inl (Finset.subset_univ _))
    rcases hT with rfl | ⟨j,B,hB,rfl⟩
    · exact Or.inl (Finset.subset_univ _)
    by_cases hij : i = j
    · subst j
      exact compatible_image (ih A B hA hB) (fun x => (i,x))
        (by intro x y h; exact congrArg Prod.snd h)
    · right; right
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,hbx⟩ := Finset.mem_image.mp hy
      exact hij (congrArg Prod.fst (hax.trans hbx.symm))

/-- Automorphisms relabel source clades to source clades. -/
theorem auto_image_cylinder (bs : List ℕ) (S : Finset (Leaves bs))
    (hS : Cylinder bs S) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g) :
    Cylinder bs (S.image g) := by
  classical
  induction bs with
  | nil =>
    change S = Finset.univ at hS
    change S.image g = Finset.univ
    rw [hS]
    ext x; simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_image.mpr ⟨g.symm x, Finset.mem_univ _, by simp⟩
  | cons b bs ih =>
    rcases hS with rfl | ⟨i,A,hA,rfl⟩
    · left
      ext x; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨g.symm x,Finset.mem_univ _,by simp⟩
    · obtain ⟨p,e,he,hform⟩ := hg
      right
      refine ⟨p i,A.image (e i),ih A hA (e i) (he i),?_⟩
      change ((A.image fun x : Leaves bs => (i,x)).image
        (fun z : Fin b × Leaves bs => (g z : Fin b × Leaves bs))) =
        (A.image (e i)).image (fun x : Leaves bs => (p i,x))
      rw [Finset.image_image,Finset.image_image]
      apply Finset.image_congr
      intro x hx
      exact hform (i,x)

/-- Exact classification; the forward implication has no fixed-size restriction. -/
theorem orbit_clade_iff_cylinder (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) : OrbitCompatible bs S ↔ Cylinder bs S := by
  constructor
  · exact orbit_clade_is_cylinder bs S hne
  · intro hS g hg
    exact cylinders_compatible bs S (S.image g) hS (auto_image_cylinder bs S hS g hg)

/-- The complete source hierarchy itself is invariant. -/
theorem source_hierarchy_invariant (bs : List ℕ) :
    Hierarchy (sourceClades bs) ∧ InvariantHierarchy bs (sourceClades bs) := by
  classical
  have listed (S : Finset (Leaves bs)) : S ∈ sourceClades bs ↔ Cylinder bs S := by
    simp [sourceClades]
  constructor
  · intro S hS T hT
    exact cylinders_compatible bs S T ((listed S).mp hS) ((listed T).mp hT)
  · intro g hg S hS
    exact (listed (S.image g)).mpr (auto_image_cylinder bs S ((listed S).mp hS) g hg)

end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
open Finset

/-- An invariant objective's unique minimizer is fixed in every clade coordinate. -/
theorem invariant_risk_fixed (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    FixedTree bs m := by
  intro g hg S
  have heq : relabel g m = m := unique_min_fixed F m hm (relabel g) (hF g hg)
  have hlen := congrArg (fun T : CladeTree (Leaves bs) => T.length (S.image g)) heq
  simpa only [relabel_image_length] using hlen.symm

/-- Main refinement theorem for an arbitrary invariant risk with unique minimizer. -/
theorem invariant_risk_refinement (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  exact fixed_tree_refines bs m (invariant_risk_fixed bs F m hm hF)

/-- Explicit finite-data equivariance: the index permutation preserves weights,
    while relabeling is an isometry on the actual distance coordinates. -/
theorem finite_risk_invariant {α I : Type*} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (d : CladeTree α → CladeTree α → ℝ) (w : I → ℝ) (sample : I → CladeTree α)
    (g : Equiv.Perm α) (p : Equiv.Perm I)
    (hw : ∀ i, w (p i) = w i)
    (hs : ∀ i, sample (p i) = relabel g (sample i))
    (hd : ∀ A B, d (relabel g A) (relabel g B) = d A B)
    (T : CladeTree α) :
    (∑ i, w i * d (relabel g T) (sample i) ^ 2) =
      ∑ i, w i * d T (sample i) ^ 2 := by
  classical
  calc
    (∑ i, w i * d (relabel g T) (sample i) ^ 2) =
        ∑ i, w (p i) * d (relabel g T) (sample (p i)) ^ 2 :=
      (Equiv.sum_comp p _).symm
    _ = ∑ i, w i * d T (sample i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hw i, hs i, hd T (sample i)]

/-- Finite-data version: any nonnegative weighted sample with the specified
    relabeling symmetry has no extraneous positive mean clade. -/
theorem finite_mean_refinement (bs : List ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (w : I → ℝ) (sample : I → CladeTree (Leaves bs))
    (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∑ i, w i * d T (sample i) ^ 2) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∃ p : Equiv.Perm I, (∀ i, w (p i) = w i) ∧
        (∀ i, sample (p i) = relabel g (sample i)))
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  apply invariant_risk_refinement bs _ m hm
  intro g hg T
  obtain ⟨p,hw,hs⟩ := hsym g hg
  exact finite_risk_invariant d w sample g p hw hs (hiso g hg) T

end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
open MeasureTheory

/-- Population-risk symmetry from literal measure preservation and isometry.
The construction of a BHV probability law is not assumed to be formalized here. -/
theorem law_risk_invariant {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (CladeTree α)]
    (d : CladeTree α → CladeTree α → ℝ) (μ : Measure (CladeTree α))
    (g : Equiv.Perm α) (hemb : MeasurableEmbedding (relabel g))
    (hpres : MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ A B, d (relabel g A) (relabel g B) = d A B)
    (T : CladeTree α) :
    (∫ Y, d (relabel g T) Y ^ 2 ∂μ) = ∫ Y, d T Y ^ 2 ∂μ := by
  calc
    (∫ Y, d (relabel g T) Y ^ 2 ∂μ) =
        ∫ Y, d (relabel g T) (relabel g Y) ^ 2 ∂μ :=
      (hpres.integral_comp hemb _).symm
    _ = ∫ Y, d T Y ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun Y => congrArg (fun z : ℝ => z ^ 2) (hiso T Y))

/-- Population version with explicit geometric/probabilistic background hypotheses. -/
theorem population_mean_refinement (bs : List ℕ)
    [MeasurableSpace (CladeTree (Leaves bs))]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (μ : Measure (CladeTree (Leaves bs))) (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∫ Y, d T Y ^ 2 ∂μ) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      MeasurableEmbedding (relabel g) ∧ MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    ∀ S, 0 < m.length S → Cylinder bs S := by
  apply invariant_risk_refinement bs _ m hm
  intro g hg T
  exact law_risk_invariant d μ g (hsym g hg).1 (hsym g hg).2 (hiso g hg) T

/-- Every forbidden clade has a concrete incompatible symmetry translate. -/
theorem forbidden_clade_witness (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) (hbad : ¬ Cylinder bs S) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ ¬ Compatible S (S.image g) := by
  classical
  by_contra h
  push_neg at h
  exact hbad (orbit_clade_is_cylinder bs S hne h)

/-- Quantitative version: approximate coordinate symmetry bounds every
    extraneous edge. This applies to actual weighted clade trees. -/
theorem approximate_symmetry_bound (bs : List ℕ) (T : CladeTree (Leaves bs))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnear : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S,
      |T.length (S.image g) - T.length S| ≤ δ) :
    ∀ S, ¬ Cylinder bs S → T.length S ≤ δ := by
  classical
  intro S hbad
  by_cases hpos : 0 < T.length S
  · have hne : S.Nonempty := by
      by_contra hn
      have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simpa [he,T.empty_zero] using hpos
    obtain ⟨g,hg,hcross⟩ := forbidden_clade_witness bs S hne hbad
    have hz : T.length (S.image g) = 0 := by
      have hn : ¬ 0 < T.length (S.image g) := fun hp => hcross (T.compatible _ _ hpos hp)
      exact le_antisymm (le_of_not_gt hn) (T.nonnegative _)
    have hh := hnear g hg S
    simpa [hz,abs_of_nonneg (T.nonnegative S)] using hh
  · exact (le_of_not_gt hpos).trans hδ

end SymmetricMeanChallenge

noncomputable section
namespace SymmetricMeanChallenge
open MeasureTheory

lemma isAuto_symm (bs : List ℕ) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g) :
    IsAuto bs g.symm := by
  classical
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨p,e,he,hform⟩ := hg
    refine ⟨p.symm, fun j => (e (p.symm j)).symm, fun j => ih _ (he _), ?_⟩
    intro x
    change Equiv.Perm (Fin b × Leaves bs) at g
    change Fin b × Leaves bs at x
    apply g.injective
    calc
      g (g.symm x) = x := g.apply_symm_apply x
      _ = g (p.symm x.1, (e (p.symm x.1)).symm x.2) := by
        exact (by simp : x = (p (p.symm x.1), e (p.symm x.1) ((e (p.symm x.1)).symm x.2))).trans
          (hform (p.symm x.1, (e (p.symm x.1)).symm x.2)).symm

/-- Every source cylinder has a depth, and every depth-clade is a cylinder. -/
theorem cylinder_iff_level (bs : List ℕ) (S : Finset (Leaves bs)) :
    Cylinder bs S ↔ ∃ d : ℕ, AtLevel bs d S := by
  induction bs with
  | nil =>
    constructor
    · intro h; exact ⟨0,h⟩
    · rintro ⟨d,hd⟩
      cases d with
      | zero => exact hd
      | succ d => exact False.elim hd
  | cons b bs ih =>
    constructor
    · rintro (h | ⟨i,A,hA,hS⟩)
      · exact ⟨0,h⟩
      · obtain ⟨d,hd⟩ := (ih A).mp hA
        exact ⟨d+1,i,A,hd,hS⟩
    · rintro ⟨d,hd⟩
      cases d with
      | zero => exact Or.inl hd
      | succ d =>
        obtain ⟨i,A,hA,hS⟩ := hd
        exact Or.inr ⟨i,A,(ih A).mpr ⟨d,hA⟩,hS⟩

/-- Literal automorphisms act transitively on each full source level. -/
theorem level_transitive (bs : List ℕ) (d : ℕ) (S T : Finset (Leaves bs))
    (hS : AtLevel bs d S) (hT : AtLevel bs d T) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ S.image g = T := by
  classical
  induction bs generalizing d with
  | nil =>
    cases d with
    | zero =>
      refine ⟨Equiv.refl _,isAuto_id [],?_⟩
      change S = Finset.univ at hS
      change T = Finset.univ at hT
      simpa [hS,hT]
    | succ d => exact False.elim hS
  | cons b bs ih =>
    cases d with
    | zero =>
      refine ⟨Equiv.refl _,isAuto_id (b :: bs),?_⟩
      change S = Finset.univ at hS
      change T = Finset.univ at hT
      simp [hS,hT]
    | succ d =>
      obtain ⟨i,A,hA,rfl⟩ := hS
      obtain ⟨j,B,hB,rfl⟩ := hT
      obtain ⟨e,he,heAB⟩ := ih d A B hA hB
      let p : Equiv.Perm (Fin b) := Equiv.swap i j
      refine ⟨Equiv.prodCongr p e,isAuto_prod b bs p e he,?_⟩
      change ((A.image fun x : Leaves bs => (i,x)).image (Equiv.prodCongr p e)) =
        B.image (fun x : Leaves bs => (j,x))
      rw [← heAB,Finset.image_image,Finset.image_image]
      apply Finset.image_congr
      intro x hx
      simp [p]

/-- Every automorphism preserves the exact depth of a source clade. -/
theorem auto_image_level (bs : List ℕ) (d : ℕ) (S : Finset (Leaves bs))
    (hS : AtLevel bs d S) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g) :
    AtLevel bs d (S.image g) := by
  classical
  induction bs generalizing d with
  | nil =>
    cases d with
    | zero =>
      change S = Finset.univ at hS
      change S.image g = Finset.univ
      rw [hS]
      ext x; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨g.symm x, Finset.mem_univ _, by simp⟩
    | succ d => exact False.elim hS
  | cons b bs ih =>
    cases d with
    | zero =>
      change S = Finset.univ at hS
      change S.image g = Finset.univ
      rw [hS]
      ext x; simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨g.symm x,Finset.mem_univ _,by simp⟩
    | succ d =>
      obtain ⟨i,A,hA,rfl⟩ := hS
      obtain ⟨p,e,he,hform⟩ := hg
      refine ⟨p i,A.image (e i),ih d A hA (e i) (he i),?_⟩
      change ((A.image fun x : Leaves bs => (i,x)).image
        (fun z : Fin b × Leaves bs => (g z : Fin b × Leaves bs))) =
        (A.image (e i)).image (fun x : Leaves bs => (p i,x))
      rw [Finset.image_image,Finset.image_image]
      apply Finset.image_congr
      intro x hx
      exact hform (i,x)

/-- Fixed trees have a single edge length for each depth. -/
theorem fixed_level_lengths (bs : List ℕ) (T : CladeTree (Leaves bs))
    (hfix : FixedTree bs T) (d : ℕ) (A B : Finset (Leaves bs))
    (hA : AtLevel bs d A) (hB : AtLevel bs d B) : T.length A = T.length B := by
  obtain ⟨g,hg,hgAB⟩ := level_transitive bs d A B hA hB
  rw [← hgAB]
  exact (hfix g hg A).symm

/-- Complete fixed-tree characterization: source support and constant lengths
    on each level are both necessary and sufficient. -/
theorem fixed_tree_iff_levels (bs : List ℕ) (T : CladeTree (Leaves bs)) :
    FixedTree bs T ↔
      (∀ S, 0 < T.length S → Cylinder bs S) ∧
      (∀ d A B, AtLevel bs d A → AtLevel bs d B → T.length A = T.length B) := by
  classical
  constructor
  · intro h
    exact ⟨fixed_tree_refines bs T h, fixed_level_lengths bs T h⟩
  · rintro ⟨hsupport,hlevels⟩ g hg S
    by_cases hS : Cylinder bs S
    · obtain ⟨d,hd⟩ := (cylinder_iff_level bs S).mp hS
      exact (hlevels d S (S.image g) hd (auto_image_level bs d S hd g hg)).symm
    · have hz : T.length S = 0 := by
        apply le_antisymm _ (T.nonnegative _)
        exact le_of_not_gt (fun hp => hS (hsupport S hp))
      have hi : ¬ Cylinder bs (S.image g) := by
        intro hc
        have hh := auto_image_cylinder bs (S.image g) hc g.symm (isAuto_symm bs g hg)
        apply hS
        have identity : (⇑g.symm ∘ ⇑g) = id := funext g.symm_apply_apply
        simpa only [Finset.image_image,identity,Finset.image_id] using hh
      have hiz : T.length (S.image g) = 0 := by
        apply le_antisymm _ (T.nonnegative _)
        exact le_of_not_gt (fun hp => hi (hsupport _ hp))
      rw [hz,hiz]

/-- Full statement of the invariant-risk theorem: support and level lengths. -/
theorem invariant_risk_classification (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ d A B, AtLevel bs d A → AtLevel bs d B → m.length A = m.length B) := by
  exact (fixed_tree_iff_levels bs m).mp (invariant_risk_fixed bs F m hm hF)

/-- Full finite-sample result, including the equal-length conclusion. -/
theorem finite_mean_classification (bs : List ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (w : I → ℝ) (sample : I → CladeTree (Leaves bs))
    (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∑ i, w i * d T (sample i) ^ 2) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∃ p : Equiv.Perm I, (∀ i, w (p i) = w i) ∧
        (∀ i, sample (p i) = relabel g (sample i)))
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  apply invariant_risk_classification bs _ m hm
  intro g hg T
  obtain ⟨p,hw,hs⟩ := hsym g hg
  exact finite_risk_invariant d w sample g p hw hs (hiso g hg) T

/-- Full population statement with explicit measure and metric interfaces. -/
theorem population_mean_classification (bs : List ℕ)
    [MeasurableSpace (CladeTree (Leaves bs))]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (μ : MeasureTheory.Measure (CladeTree (Leaves bs))) (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∫ Y, d T Y ^ 2 ∂μ) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      MeasurableEmbedding (relabel g) ∧ MeasureTheory.MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  apply invariant_risk_classification bs _ m hm
  intro g hg T
  exact law_risk_invariant d μ g (hsym g hg).1 (hsym g hg).2 (hiso g hg) T

end SymmetricMeanChallenge
