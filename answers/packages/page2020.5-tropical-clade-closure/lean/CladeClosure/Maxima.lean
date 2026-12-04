import CladeClosure.Defs

namespace CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]

theorem le_finiteMax (f : I → ℝ) (j : I) : f j ≤ finiteMax f := by
  exact Finset.le_sup' f (Finset.mem_univ j)

theorem finiteMax_le (f : I → ℝ) (r : ℝ) (h : ∀ j, f j ≤ r) :
    finiteMax f ≤ r := by
  exact Finset.sup'_le Finset.univ_nonempty f (fun j _ => h j)

theorem finiteMax_attained (f : I → ℝ) : ∃ j, finiteMax f = f j := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

theorem finiteMax_lt_iff (f : I → ℝ) (r : ℝ) :
    finiteMax f < r ↔ ∀ j, f j < r := by
  simp [finiteMax, Finset.sup'_lt_iff]

theorem lt_finiteMax_iff (f : I → ℝ) (r : ℝ) :
    r < finiteMax f ↔ ∃ j, r < f j := by
  simp [finiteMax, Finset.lt_sup'_iff]

theorem internal_le_height (u : Dissimilarity X) {C : Finset X} (hC : HasPair C)
    {a b : X} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    u a b ≤ height u C hC := by
  exact Finset.le_sup' (fun p : X × X => u p.1 p.2)
    (s := internalPairs C) (b := (a, b)) (by simp [internalPairs, ha, hb, hab])

theorem height_le (u : Dissimilarity X) {C : Finset X} (hC : HasPair C) (r : ℝ)
    (h : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → u a b ≤ r) :
    height u C hC ≤ r := by
  apply Finset.sup'_le
  intro p hp
  simp only [internalPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
  exact h p.1 hp.1.1 p.2 hp.1.2 hp.2

theorem height_attained (u : Dissimilarity X) {C : Finset X} (hC : HasPair C) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ height u C hC = u a b := by
  rcases Finset.exists_mem_eq_sup' (internalPairs_nonempty hC)
    (fun p : X × X => u p.1 p.2) with ⟨p, hp, heq⟩
  simp only [internalPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
  exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, heq⟩

theorem height_mono (u : Dissimilarity X) {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hCD : C ⊆ D) :
    height u C hC ≤ height u D hD := by
  apply height_le
  intro a ha b hb hab
  exact internal_le_height u hD (hCD ha) (hCD hb) hab

theorem clade_iff_height (u : Dissimilarity X) {C : Finset X} (hC : HasPair C) :
    IsClade u C ↔ ∀ x ∈ C, ∀ y, y ∉ C → height u C hC < u x y := by
  constructor
  · intro h x hx y hy
    rcases height_attained u hC with ⟨a, ha, b, hb, hab, heq⟩
    rw [heq]
    exact h a ha b hb hab x hx y hy
  · intro h a ha b hb hab x hx y hy
    exact lt_of_le_of_lt (internal_le_height u hC ha hb hab) (h x hx y hy)

theorem tropical_ultrametric (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (weights : I → ℝ) :
    IsUltrametric (tropical U weights) := by
  constructor
  · intro a b
    apply congrArg finiteMax
    funext j
    rw [(hU j).1 a b]
  · intro a b c hab hac hbc
    apply finiteMax_le
    intro j
    have hj := (hU j).2 a b c hab hac hbc
    have h₁ := le_finiteMax (fun i => weights i + U i a c) j
    have h₂ := le_finiteMax (fun i => weights i + U i b c) j
    change weights j + U j a b ≤ max (tropical U weights a c) (tropical U weights b c)
    have hshift : weights j + max (U j a c) (U j b c) =
        max (weights j + U j a c) (weights j + U j b c) := by
      rw [add_max]
    calc
      weights j + U j a b ≤ weights j + max (U j a c) (U j b c) := add_le_add_right hj _
      _ = max (weights j + U j a c) (weights j + U j b c) := hshift
      _ ≤ max (tropical U weights a c) (tropical U weights b c) := max_le_max h₁ h₂

theorem canonical_in_hull (U : I → Dissimilarity X) {C : Finset X} (hC : HasPair C) :
    InHull U (canonical U C hC) := by
  exact ⟨fun j => -height (U j) C hC, fun _ _ _ => rfl⟩

theorem canonical_height (U : I → Dissimilarity X) {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 := by
  apply le_antisymm
  · apply height_le
    intro a ha b hb hab
    apply finiteMax_le
    intro j
    have hj := internal_le_height (U j) hC ha hb hab
    linarith
  · obtain ⟨j⟩ := ‹Nonempty I›
    rcases height_attained (U j) hC with ⟨a, ha, b, hb, hab, heq⟩
    have hj := le_finiteMax (fun i => -height (U i) C hC + U i a b) j
    have hh := internal_le_height (canonical U C hC) hC ha hb hab
    change -height (U j) C hC + U j a b ≤ canonical U C hC a b at hj
    linarith

theorem normalized_le_canonical (U : I → Dissimilarity X) (weights : I → ℝ)
    {C : Finset X} (hC : HasPair C) (a b : X) :
    tropical U weights a b - height (tropical U weights) C hC ≤ canonical U C hC a b := by
  rcases finiteMax_attained (fun j => weights j + U j a b) with ⟨j, hj⟩
  rcases height_attained (U j) hC with ⟨x, hx, y, hy, hxy, heq⟩
  have hxy₁ := le_finiteMax (fun i => weights i + U i x y) j
  have hxy₂ := internal_le_height (tropical U weights) hC hx hy hxy
  have hab₁ := le_finiteMax (fun i => -height (U i) C hC + U i a b) j
  change tropical U weights a b = weights j + U j a b at hj
  change weights j + U j x y ≤ tropical U weights x y at hxy₁
  change -height (U j) C hC + U j a b ≤ canonical U C hC a b at hab₁
  linarith

theorem canonical_is_greatest_normalized (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    height (canonical U C hC) C hC = 0 ∧
      ∀ weights a b, height (tropical U weights) C hC ≤ 0 →
        tropical U weights a b ≤ canonical U C hC a b := by
  refine ⟨canonical_height U hC, ?_⟩
  intro weights a b h
  have := normalized_le_canonical U weights hC a b
  linarith

theorem canonical_clade_iff (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    IsClade (canonical U C hC) C ↔
      ∀ x ∈ C, ∀ y, y ∉ C → ∃ j, height (U j) C hC < U j x y := by
  rw [clade_iff_height _ hC, canonical_height]
  constructor
  · intro h x hx y hy
    have hh := (lt_finiteMax_iff (fun j => -height (U j) C hC + U j x y) 0).1
      (h x hx y hy)
    rcases hh with ⟨j, hj⟩
    exact ⟨j, by linarith⟩
  · intro h x hx y hy
    rcases h x hx y hy with ⟨j, hj⟩
    apply (lt_finiteMax_iff (fun j => -height (U j) C hC + U j x y) 0).2
    exact ⟨j, by linarith⟩

theorem realizable_iff_canonical (U : I → Dissimilarity X)
    {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔ IsClade (canonical U C hC) C := by
  constructor
  · rintro ⟨weights, isClade⟩
    apply (clade_iff_height _ hC).2
    intro x hx y hy
    have hh := (clade_iff_height _ hC).1 isClade x hx y hy
    have hd := normalized_le_canonical U weights hC x y
    rw [canonical_height]
    linarith
  · intro h
    exact ⟨fun j => -height (U j) C hC, h⟩

variable [Fintype X]

theorem separation_maximum (U : I → Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) (weights : I → ℝ) :
    separation (tropical U weights) C hC hproper ≤
      separation (canonical U C hC) C hC hproper := by
  rcases Finset.exists_mem_eq_inf' (crossPairs_nonempty hC hproper)
    (fun p : X × X => canonical U C hC p.1 p.2) with ⟨p, hp, heq⟩
  have hlo := Finset.inf'_le (fun q : X × X => tropical U weights q.1 q.2) hp
  have hdom := normalized_le_canonical U weights hC p.1 p.2
  unfold separation
  rw [canonical_height, heq]
  linarith

theorem clade_iff_positive_separation (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (hproper : ∃ y, y ∉ C) :
    IsClade u C ↔ 0 < separation u C hC hproper := by
  rw [clade_iff_height _ hC]
  unfold separation
  rw [sub_pos, Finset.lt_inf'_iff]
  constructor
  · intro h p hp
    simp only [crossPairs, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    exact h p.1 hp.1 p.2 hp.2
  · intro h x hx y hy
    exact h (x, y) (by simp [crossPairs, hx, hy])

end CladeClosure
