import BinaryUltrametricDeletion.Defs

namespace BinaryUltrametricDeletion

variable {n : ℕ}

@[simp] theorem u_fst (i : Fin n) : (u i).1 = i := rfl
@[simp] theorem w_fst (i : Fin n) : (w i).1 = i := rfl
@[simp] theorem u_snd (i : Fin n) : (u i).2 = true := rfl
@[simp] theorem w_snd (i : Fin n) : (w i).2 = false := rfl

@[simp] theorem u_ne_w (i j : Fin n) : u i ≠ w j := by
  simp [u, w]

@[simp] theorem w_ne_u (i j : Fin n) : w i ≠ u j := by
  simp [u, w]

theorem u_injective : Function.Injective (@u n) := by
  intro i j h
  exact congrArg Prod.fst h

@[simp] theorem mem_retained (K : Finset (Label n)) (x : Label n) :
    x ∈ retained K ↔ x ∉ K := by
  simp [retained]

@[simp] theorem mem_coverDeletions (C : Finset (Fin n)) (x : Label n) :
    x ∈ coverDeletions C ↔ x.1 ∈ C ∧ x.2 = true := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hi, rfl⟩
  · rintro ⟨hi, hb⟩
    apply Finset.mem_image.mpr
    refine ⟨x.1, hi, ?_⟩
    apply Prod.ext
    · rfl
    · exact hb.symm

@[simp] theorem card_coverDeletions (C : Finset (Fin n)) :
    (coverDeletions C).card = C.card := by
  exact Finset.card_image_of_injective C u_injective

theorem card_deletionCover_le (K : Finset (Label n)) :
    (deletionCover K).card ≤ K.card :=
  Finset.card_image_le

theorem card_retained (K : Finset (Label n)) :
    (retained K).card = 2 * n - K.card := by
  unfold retained
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ K)]
  simp [Label, Nat.mul_comm]

theorem card_retained_coverDeletions (C : Finset (Fin n)) :
    (retained (coverDeletions C)).card = n + (n - C.card) := by
  rw [card_retained, card_coverDeletions]
  have hc : C.card ≤ n := by simpa using Finset.card_le_univ C
  omega

@[simp] theorem canonicalDistance_self (x : Label n) :
    canonicalDistance n x x = 0 := by
  simp [canonicalDistance]

theorem canonicalDistance_symm (x y : Label n) :
    canonicalDistance n x y = canonicalDistance n y x := by
  by_cases hxy : x = y
  · subst y
    rfl
  by_cases hij : x.1 = y.1
  · simp only [canonicalDistance, if_neg hxy, if_neg (Ne.symm hxy), if_pos hij, if_pos hij.symm]
  · simp [canonicalDistance, hxy, Ne.symm hxy, hij, Ne.symm hij,
      crossHeight, max_comm]

theorem canonicalDistance_bounds {x y : Label n} (hxy : x ≠ y) :
    4 * n ≤ canonicalDistance n x y ∧ canonicalDistance n x y ≤ 5 * n := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  simp only [canonicalDistance, if_neg hxy]
  split_ifs <;> simp [crossHeight] <;> omega

/-- The increasing group heights define an ultrametric before any deletions. -/
theorem canonicalDistance_ultra (x y z : Label n) :
    canonicalDistance n x z ≤
      max (canonicalDistance n x y) (canonicalDistance n y z) := by
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hyz : y = z
  · subst z
    simp
  by_cases hxz : x = z
  · subst z
    simp
  simp only [canonicalDistance, if_neg hxy, if_neg hyz, if_neg hxz,
    Fin.ext_iff, crossHeight]
  split_ifs <;> omega

theorem canonicalDistance_isUltraOn (S : Finset (Label n)) :
    IsUltraOn (canonicalDistance n) S := by
  intro x _ y _ z _
  exact canonicalDistance_ultra x y z

theorem three_labels_not_same_group {x y z : Label n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ (x.1.val = y.1.val ∧ y.1.val = z.1.val) := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  rcases z with ⟨k, c⟩
  rintro ⟨hij, hjk⟩
  have hij' : i = j := Fin.ext hij
  have hjk' : j = k := Fin.ext hjk
  subst j
  subst k
  cases a <;> cases b <;> cases c <;> simp_all

/-- The hierarchy has no hidden multifurcation: every distinct triple is resolved. -/
theorem canonicalDistance_no_equilateral {x y z : Label n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    canonicalDistance n x y ≠ canonicalDistance n x z ∨
      canonicalDistance n x y ≠ canonicalDistance n y z := by
  by_contra h
  push_neg at h
  have hgroup := three_labels_not_same_group hxy hyz hxz
  simp only [canonicalDistance, if_neg hxy, if_neg hyz, if_neg hxz,
    Fin.ext_iff, crossHeight] at h
  split_ifs at h <;> omega

theorem canonicalDistance_noEquilateralOn (S : Finset (Label n)) :
    NoEquilateralOn (canonicalDistance n) S := by
  intro x _ y _ z _ hxy hyz hxz
  exact canonicalDistance_no_equilateral hxy hyz hxz

section Graph

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem cover_iff_complement_independent (C : Finset (Fin n)) :
    IsVertexCover G C ↔ IsIndependent G (Finset.univ \ C) := by
  constructor
  · intro hC i hi j hj he
    have hi' : i ∉ C := by simpa using hi
    have hj' : j ∉ C := by simpa using hj
    rcases hC i j he with hic | hjc
    · exact hi' hic
    · exact hj' hjc
  · intro hI i j he
    by_cases hi : i ∈ C
    · exact Or.inl hi
    by_cases hj : j ∈ C
    · exact Or.inr hj
    exact (hI i (by simp [hi]) j (by simp [hj]) he).elim

theorem card_complement (C : Finset (Fin n)) :
    (Finset.univ \ C).card = n - C.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ C)]
  simp

theorem retained_cover_size_independentComplement (C : Finset (Fin n)) :
    (retained (coverDeletions C)).card = n + (Finset.univ \ C).card := by
  rw [card_retained_coverDeletions, card_complement]

theorem coverAtMost_iff_independentAtLeast (k : ℕ) :
    CoverAtMost G k ↔
      ∃ I : Finset (Fin n), IsIndependent G I ∧ n - k ≤ I.card := by
  constructor
  · rintro ⟨C, hsize, hC⟩
    refine ⟨Finset.univ \ C, (cover_iff_complement_independent G C).mp hC, ?_⟩
    rw [card_complement]
    omega
  · rintro ⟨I, hI, hsize⟩
    have hc : IsVertexCover G (Finset.univ \ I) := by
      apply (cover_iff_complement_independent G _).mpr
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)]
      exact hI
    refine ⟨Finset.univ \ I, ?_, hc⟩
    rw [card_complement]
    omega

@[simp] theorem reductionDistance_self (x : Label n) :
    reductionDistance G x x = 0 := by
  simp [reductionDistance]

theorem reductionDistance_symm (x y : Label n) :
    reductionDistance G x y = reductionDistance G y x := by
  have hb : (x.2 = true ∧ y.2 = true ∧ G.Adj x.1 y.1) ↔
      (y.2 = true ∧ x.2 = true ∧ G.Adj y.1 x.1) := by
    constructor
    · rintro ⟨hx, hy, he⟩
      exact ⟨hy, hx, G.adj_symm he⟩
    · rintro ⟨hy, hx, he⟩
      exact ⟨hx, hy, G.adj_symm he⟩
  unfold reductionDistance
  rw [canonicalDistance_symm y x]
  by_cases h : x.2 = true ∧ y.2 = true ∧ G.Adj x.1 y.1
  · simp only [if_pos h, if_pos (hb.mp h)]
  · simp only [if_neg h, if_neg (mt hb.mpr h)]

theorem reductionDistance_bounds {x y : Label n} (hxy : x ≠ y) :
    4 * n ≤ reductionDistance G x y ∧ reductionDistance G x y ≤ 5 * n := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  by_cases hb : x.2 = true ∧ y.2 = true ∧ G.Adj x.1 y.1
  · have hij := G.ne_of_adj hb.2.2
    have hv : x.1.val ≠ y.1.val := fun h => hij (Fin.ext h)
    simp only [reductionDistance, if_pos hb, canonicalDistance, if_neg hxy,
      if_neg hij, crossHeight]
    omega
  · simpa only [reductionDistance, if_neg hb] using
      (canonicalDistance_bounds hxy)

theorem reductionDistance_pos {x y : Label n} (hxy : x ≠ y) :
    0 < reductionDistance G x y := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.1.isLt
  have hb := reductionDistance_bounds G hxy
  omega

/-- Every triangle on three distinct taxa satisfies the strict ordinary inequality. -/
theorem reductionDistance_strict_triangle {x y z : Label n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    reductionDistance G x z < reductionDistance G x y + reductionDistance G y z := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.1.isLt
  have h₁ := reductionDistance_bounds G hxy
  have h₂ := reductionDistance_bounds G hyz
  have h₃ := reductionDistance_bounds G hxz
  omega

theorem reductionDistance_triangle (x y z : Label n) :
    reductionDistance G x z ≤ reductionDistance G x y + reductionDistance G y z := by
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hyz : y = z
  · subst z
    simp
  by_cases hxz : x = z
  · subst z
    simp
  exact le_of_lt (reductionDistance_strict_triangle G hxy hyz hxz)

@[simp] theorem reductionDistance_u_w (i : Fin n) :
    reductionDistance G (u i) (w i) = 4 * n := by
  simp [reductionDistance, canonicalDistance, u, w]

@[simp] theorem reductionDistance_w_u (i : Fin n) :
    reductionDistance G (w i) (u i) = 4 * n := by
  simp [reductionDistance, canonicalDistance, u, w]

theorem reductionDistance_w_u_ne {i j : Fin n} (hij : i ≠ j) :
    reductionDistance G (w i) (u j) = crossHeight n i j := by
  simp [reductionDistance, canonicalDistance, u, w, hij]

theorem reductionDistance_u_u_edge {i j : Fin n} (he : G.Adj i j) :
    reductionDistance G (u i) (u j) = crossHeight n i j - 1 := by
  have hij := G.ne_of_adj he
  simp [reductionDistance, canonicalDistance, u, hij, he]

/-- An arbitrary successful deletion set touches a vertex cover. -/
theorem deletionCover_isVertexCover (K : Finset (Label n))
    (hK : IsUltraOn (reductionDistance G) (retained K)) :
    IsVertexCover G (deletionCover K) := by
  intro i j he
  by_cases hi : i ∈ deletionCover K
  · exact Or.inl hi
  by_cases hj : j ∈ deletionCover K
  · exact Or.inr hj
  have hui : u i ∈ retained K := by
    rw [mem_retained]
    intro hk
    exact hi (Finset.mem_image.mpr ⟨u i, hk, rfl⟩)
  have hwi : w i ∈ retained K := by
    rw [mem_retained]
    intro hk
    exact hi (Finset.mem_image.mpr ⟨w i, hk, rfl⟩)
  have huj : u j ∈ retained K := by
    rw [mem_retained]
    intro hk
    exact hj (Finset.mem_image.mpr ⟨u j, hk, rfl⟩)
  have ht := hK (w i) hwi (u i) hui (u j) huj
  rw [reductionDistance_w_u_ne G (G.ne_of_adj he),
    reductionDistance_w_u, reductionDistance_u_u_edge G he] at ht
  simp only [crossHeight] at ht
  omega

/-- Deleting the selected `u` labels removes every modified distance entry. -/
theorem reductionDistance_eq_canonical_of_cover
    {C : Finset (Fin n)} (hC : IsVertexCover G C)
    {x y : Label n} (hx : x ∈ retained (coverDeletions C))
    (hy : y ∈ retained (coverDeletions C)) :
    reductionDistance G x y = canonicalDistance n x y := by
  have hbad : ¬ (x.2 = true ∧ y.2 = true ∧ G.Adj x.1 y.1) := by
    rintro ⟨hxb, hyb, he⟩
    rcases hC x.1 y.1 he with hxc | hyc
    · exact (mem_retained _ _).mp hx ((mem_coverDeletions _ _).mpr ⟨hxc, hxb⟩)
    · exact (mem_retained _ _).mp hy ((mem_coverDeletions _ _).mpr ⟨hyc, hyb⟩)
  simp only [reductionDistance, if_neg hbad]

theorem coverDeletions_isUltraOn {C : Finset (Fin n)} (hC : IsVertexCover G C) :
    IsUltraOn (reductionDistance G) (retained (coverDeletions C)) := by
  intro x hx y hy z hz
  rw [reductionDistance_eq_canonical_of_cover G hC hx hz,
    reductionDistance_eq_canonical_of_cover G hC hx hy,
    reductionDistance_eq_canonical_of_cover G hC hy hz]
  exact canonicalDistance_ultra x y z

theorem coverDeletions_noEquilateralOn {C : Finset (Fin n)}
    (hC : IsVertexCover G C) :
    NoEquilateralOn (reductionDistance G) (retained (coverDeletions C)) := by
  intro x hx y hy z hz hxy hyz hxz
  rw [reductionDistance_eq_canonical_of_cover G hC hx hy,
    reductionDistance_eq_canonical_of_cover G hC hx hz,
    reductionDistance_eq_canonical_of_cover G hC hy hz]
  exact canonicalDistance_no_equilateral hxy hyz hxz

/-- Exact budget equivalence; both witness maps have nonincreasing deletion cost. -/
theorem ultraDeletionAtMost_iff_coverAtMost (k : ℕ) :
    UltraDeletionAtMost G k ↔ CoverAtMost G k := by
  constructor
  · rintro ⟨K, hsize, hK⟩
    exact ⟨deletionCover K, (card_deletionCover_le K).trans hsize,
      deletionCover_isVertexCover G K hK⟩
  · rintro ⟨C, hsize, hC⟩
    refine ⟨coverDeletions C, ?_, coverDeletions_isUltraOn G hC⟩
    simpa only [card_coverDeletions] using hsize

theorem ultraDeletionAtMost_set_eq :
    {k : ℕ | UltraDeletionAtMost G k} = {k : ℕ | CoverAtMost G k} := by
  ext k
  exact ultraDeletionAtMost_iff_coverAtMost G k

/-- In particular the two optimization problems have exactly the same minimum. -/
theorem ultraDeletion_minimum_iff_cover_minimum (t : ℕ) :
    IsLeast {k : ℕ | UltraDeletionAtMost G k} t ↔
      IsLeast {k : ℕ | CoverAtMost G k} t := by
  rw [ultraDeletionAtMost_set_eq G]

/-- The catalogue's promise that the full matrix is invalid holds exactly for graphs with edges. -/
theorem full_ultrametric_iff_edgeless :
    IsUltraOn (reductionDistance G) Finset.univ ↔ ∀ i j, ¬ G.Adj i j := by
  constructor
  · intro h i j he
    have ht := h (w i) (Finset.mem_univ _) (u i) (Finset.mem_univ _)
      (u j) (Finset.mem_univ _)
    rw [reductionDistance_w_u_ne G (G.ne_of_adj he),
      reductionDistance_w_u, reductionDistance_u_u_edge G he] at ht
    simp only [crossHeight] at ht
    omega
  · intro h
    have heq : reductionDistance G = canonicalDistance n := by
      funext x y
      simp [reductionDistance, h x.1 y.1]
    rw [heq]
    exact canonicalDistance_isUltraOn _

end Graph

end BinaryUltrametricDeletion
