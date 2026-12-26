import SymmetricMean.Classification

noncomputable section
namespace SymmetricMean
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

end SymmetricMean
