import CommonOutgroup.Blocks

namespace CommonOutgroup

open Finset

variable {s : ℕ}

theorem sparse_sub_dense (x y : TwoBlocks s) :
    (sparseGraph s).Adj x y → (denseGraph s).Adj x y := by
  intro h
  exact ⟨h.1, h.2.1⟩

theorem sparse_covered (hs : 2 ≤ s) : Covered (sparseGraph s) := by
  rintro ⟨b, i⟩
  by_cases hi : i.val = 0
  · refine ⟨(b, ⟨1, by omega⟩), rfl, ?_, Or.inl hi⟩
    intro heq
    have h := congrArg Fin.val heq
    simp only at h
    omega
  · refine ⟨(b, ⟨0, by omega⟩), rfl, ?_, Or.inr rfl⟩
    intro heq
    exact hi (congrArg Fin.val heq)

theorem dense_covered (hs : 2 ≤ s) : Covered (denseGraph s) := by
  intro x
  rcases sparse_covered hs x with ⟨y, hxy⟩
  exact ⟨y, sparse_sub_dense x y hxy⟩

theorem dense_fits_separated : Fits (denseGraph s) (separated s) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ h
  exact ((separated_some_none b c i j).mpr h).2

theorem sparse_fits_separated : Fits (sparseGraph s) (separated s) := by
  intro x y hxy
  exact dense_fits_separated x y (sparse_sub_dense x y hxy)

theorem Reach.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G K : SimpleGraph V} (hGK : ∀ x y, G.Adj x y → K.Adj x y)
    {x y : V} (h : Reach G x y) : Reach K x y := by
  exact Relation.ReflTransGen.mono hGK x y h

theorem dense_reach_side {x y : TwoBlocks s} (h : Reach (denseGraph s) x y) :
    x.1 = y.1 := by
  induction h with
  | refl => rfl
  | tail hxy hyz ih => exact ih.trans hyz.1

theorem sparse_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (sparseGraph s) x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    exact dense_reach_side (Reach.mono sparse_sub_dense h)
  · rcases x with ⟨b, i⟩
    rcases y with ⟨c, j⟩
    intro hbc
    change b = c at hbc
    subst c
    by_cases hij : i = j
    · subst j
      exact Relation.ReflTransGen.refl
    · by_cases hi : i.val = 0
      · exact Relation.ReflTransGen.head ⟨rfl, hij, Or.inl hi⟩ Relation.ReflTransGen.refl
      · by_cases hj : j.val = 0
        · exact Relation.ReflTransGen.head ⟨rfl, hij, Or.inr hj⟩ Relation.ReflTransGen.refl
        · let zero : Fin s := ⟨0, by omega⟩
          have hiz : i ≠ zero := fun h => hi (congrArg Fin.val h)
          have hzj : zero ≠ j := fun h => hj (congrArg Fin.val h.symm)
          exact Relation.ReflTransGen.head (b := (b, zero)) ⟨rfl, hiz, Or.inr rfl⟩
            (Relation.ReflTransGen.head ⟨rfl, hzj, Or.inl rfl⟩ Relation.ReflTransGen.refl)

theorem dense_reach_iff (hs : 1 ≤ s) (x y : TwoBlocks s) :
    Reach (denseGraph s) x y ↔ x.1 = y.1 := by
  exact ⟨dense_reach_side, fun h =>
    Reach.mono sparse_sub_dense ((sparse_reach_iff hs x y).mpr h)⟩

theorem component_eq_side (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) (x : TwoBlocks s) :
    component G x = side x.1 := by
  classical
  ext y
  cases y with
  | none => simp [component]
  | some y => rcases y with ⟨b, i⟩; simp [component, hG, eq_comm]

theorem build_eq_separated (hs : 1 ≤ s) (G : SimpleGraph (TwoBlocks s))
    (hG : ∀ x y, Reach G x y ↔ x.1 = y.1) :
    buildHierarchy G = separated s := by
  classical
  have himage : (univ : Finset (TwoBlocks s)).image (component G) =
      {side false, side true} := by
    ext C
    constructor
    · intro hC
      rcases mem_image.mp hC with ⟨x, hx, rfl⟩
      rw [component_eq_side G hG x]
      cases x.1 <;> simp
    · intro hC
      simp only [mem_insert, mem_singleton] at hC
      let zero : Fin s := ⟨0, by omega⟩
      rcases hC with rfl | rfl
      · exact mem_image.mpr ⟨(false, zero), mem_univ _, component_eq_side G hG _⟩
      · exact mem_image.mpr ⟨(true, zero), mem_univ _, component_eq_side G hG _⟩
  simp only [buildHierarchy, himage, separated]

theorem dense_build (hs : 2 ≤ s) :
    buildHierarchy (denseGraph s) = separated s :=
  build_eq_separated (by omega) _ (dense_reach_iff (by omega))

theorem sparse_build (hs : 2 ≤ s) :
    buildHierarchy (sparseGraph s) = separated s :=
  build_eq_separated (by omega) _ (sparse_reach_iff (by omega))

theorem dense_build_score (hs : 2 ≤ s) :
    IsTree (buildHierarchy (denseGraph s)) ∧
    Fits (denseGraph s) (buildHierarchy (denseGraph s)) ∧
    score (buildHierarchy (denseGraph s)) = denseTotal s := by
  rw [dense_build hs]
  exact ⟨separated_tree hs, dense_fits_separated, separated_score⟩

theorem sparse_build_score (hs : 2 ≤ s) :
    IsTree (buildHierarchy (sparseGraph s)) ∧
    Fits (sparseGraph s) (buildHierarchy (sparseGraph s)) ∧
    score (buildHierarchy (sparseGraph s)) = denseTotal s := by
  rw [sparse_build hs]
  exact ⟨separated_tree hs, sparse_fits_separated, separated_score⟩

end CommonOutgroup
