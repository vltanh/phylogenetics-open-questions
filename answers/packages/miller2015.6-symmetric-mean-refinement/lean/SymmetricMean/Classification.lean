import SymmetricMean.Basic

noncomputable section
namespace SymmetricMean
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

end SymmetricMean
