module

public import StrandFibres.TreeDefs
public import StrandFibres.Views
public import StrandFibres.Contraction

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {X : Type*}

theorem Canopy.mem_right (G : Canopy X) (x y : X) : y ∈ G.common x y := by
  rw [G.flip]
  exact G.mem _ _

theorem Canopy.single (G : Canopy X) (x : X) : Node G {x} :=
  ⟨x,x,G.tip x⟩

theorem Canopy.whole [Nonempty X] (G : Canopy X) : Node G Set.univ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,_,hy⟩ := G.across x
  exact ⟨x,y,hy⟩

theorem Canopy.distinct (G : Canopy X) (x y : X)
    (h : G.common x y = Set.univ) : x ≠ y := by
  rintro rfl
  obtain ⟨z,hz,_⟩ := G.across x
  have hm : z ∈ G.common x x := h.symm ▸ Set.mem_univ z
  exact hz (Set.mem_singleton_iff.mp (G.tip x ▸ hm)).symm

theorem Branch.node {G : Canopy X} {C : Set X} (h : Branch G C) : Node G C := by
  obtain ⟨x,y,_,rfl⟩ := h
  exact ⟨x,y,rfl⟩

/-- `lem:clade` A pair clade contains a third leaf exactly when one of the enlarged pairs has that clade. -/
theorem pair_clade (G : Canopy X) (x y z : X) :
    z ∈ G.common x y ↔ G.common x y = G.common x z ∨ G.common x y = G.common y z := by
  constructor
  · intro h
    have hx := G.mem x y
    have hy := G.mem_right x y
    rcases G.nested x z y z z (G.mem_right _ _) (G.mem_right _ _) with hl|hr
    · exact .inr (Set.Subset.antisymm (G.least x y y z (hl (G.mem _ _)) (G.mem _ _))
        (G.least y z x y hy h))
    · exact .inl (Set.Subset.antisymm (G.least x y x z (G.mem _ _) (hr (G.mem _ _)))
        (G.least x z x y hx h))
  · rintro (h|h) <;> rw [h] <;> exact G.mem_right _ _

variable {ι : Type*} [Fintype ι] {c : Equiv.Perm ι} {T : Process X ι}

theorem Admissible.valid_first (hT : Admissible c T) (x y : X) :
    Regular (arm T x y) ∧ SymmetricUnder c (arm T x y) :=
  hT.valid _ _ ⟨x,y,rfl⟩ (T.shape.single x) (Set.singleton_subset_iff.mpr (T.shape.mem x y))

theorem Admissible.valid_last (hT : Admissible c T) (x y : X) :
    Regular (T.path (T.shape.common x y) {y}) ∧
    SymmetricUnder c (T.path (T.shape.common x y) {y}) :=
  hT.valid _ _ ⟨x,y,rfl⟩ (T.shape.single y)
    (Set.singleton_subset_iff.mpr (T.shape.mem_right x y))

variable [Nonempty X]

theorem Admissible.valid_down (hT : Admissible c T) (C : Set X) (hC : Node T.shape C) :
    Regular (down T C) ∧ SymmetricUnder c (down T C) :=
  hT.valid _ _ T.shape.whole hC (Set.subset_univ _)

theorem Admissible.marginal_top (hT : Admissible c T) :
    marginal T Set.univ = T.prior := by
  ext j
  simp [marginal,down,hT.refl Set.univ T.shape.whole,identityTable,flow]

theorem Admissible.positive (hT : Admissible c T) (C : Set X) (hC : Node T.shape C) :
    ∀ i, 0 < marginal T C i := by
  intro i
  have hr := (hT.valid_down C hC).1
  obtain ⟨j,hj⟩ : ∃ j, down T C j i ≠ 0 := by
    by_contra! hn
    obtain ⟨a,ha⟩ := flow_onto hr.2.1 (identityTable ι i)
    have h := congrFun ha i
    simp [flow,hn,identityTable] at h
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hT.prob.1 k).le (hr.2.2 k i))
    ⟨j,Finset.mem_univ j,mul_pos (hT.prob.1 j) (lt_of_le_of_ne (hr.2.2 j i) (Ne.symm hj))⟩

theorem Admissible.decreases (hT : Admissible c T) (x y : X) (hn : x ≠ y)
    (h : T.shape.common x y ≠ Set.univ) :
    intensity c (marginal T (T.shape.common x y)) < intensity c T.prior := by
  have hC : Node T.shape (T.shape.common x y) := ⟨x,y,rfl⟩
  obtain ⟨ha,hb⟩ := hT.valid_down _ hC
  have hm := hT.mix _ _ T.shape.whole ⟨x,y,hn,rfl⟩ (Set.subset_univ _) h
  exact intensity_strict c _ ha hb hm _ _ hT.prob.1 (hT.positive _ hC) rfl hT.simple

end StrandFibres
