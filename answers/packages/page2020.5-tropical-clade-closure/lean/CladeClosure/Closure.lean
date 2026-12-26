import CladeClosure.Maxima

namespace CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

theorem mem_treeClosure_iff (u : Dissimilarity X) {C : Finset X}
    (hC : HasPair C) (y : X) :
    y ∈ treeClosure u C ↔ ∀ x ∈ C, x = y ∨ u x y ≤ height u C hC := by
  classical
  simp [treeClosure, hC]

theorem mem_hullClosure_iff (U : I → Dissimilarity X) (C : Finset X) (x : X) :
    x ∈ hullClosure U C ↔ ∀ j, x ∈ treeClosure (U j) C := by
  classical
  simp [hullClosure]

theorem treeClosure_extensive (u : Dissimilarity X) (C : Finset X) :
    C ⊆ treeClosure u C := by
  classical
  by_cases hC : HasPair C
  · intro y hy
    apply (mem_treeClosure_iff u hC y).2
    intro x hx
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (internal_le_height u hC hx hy hxy)
  · simp [treeClosure, hC]

theorem hullClosure_extensive (U : I → Dissimilarity X) (C : Finset X) :
    C ⊆ hullClosure U C := by
  intro x hx
  apply (mem_hullClosure_iff U C x).2
  intro j
  exact treeClosure_extensive (U j) C hx

theorem mem_treeClosure_iff_anchor (u : Dissimilarity X) (hu : IsUltrametric u)
    {C : Finset X} (hC : HasPair C) {x y : X} (hx : x ∈ C) (hy : y ∉ C) :
    y ∈ treeClosure u C ↔ u x y ≤ height u C hC := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  constructor
  · intro h
    exact ((mem_treeClosure_iff u hC y).1 h x hx).resolve_left hxy
  · intro h
    apply (mem_treeClosure_iff u hC y).2
    intro a ha
    have hay : a ≠ y := fun e => hy (e ▸ ha)
    by_cases hax : a = x
    · subst a
      exact Or.inr h
    · right
      have htri := hu.2 a y x hay hax hxy.symm
      have hnear := internal_le_height u hC ha hx hax
      rw [hu.1 y x] at htri
      exact htri.trans (max_le hnear h)

theorem treeClosure_internal_bound (u : Dissimilarity X) (hu : IsUltrametric u)
    {C : Finset X} (hC : HasPair C) {a b : X}
    (ha : a ∈ treeClosure u C) (hb : b ∈ treeClosure u C) (hab : a ≠ b) :
    u a b ≤ height u C hC := by
  rcases hC with ⟨x, hx, z, hz, hxz⟩
  have hC : HasPair C := ⟨x, hx, z, hz, hxz⟩
  have hxa := (mem_treeClosure_iff u hC a).1 ha x hx
  have hxb := (mem_treeClosure_iff u hC b).1 hb x hx
  by_cases hax : a = x
  · subst a
    exact hxb.resolve_left hab
  · by_cases hbx : b = x
    · subst b
      rw [hu.1 a x]
      exact hxa.resolve_left (Ne.symm hax)
    · have htri := hu.2 a b x hab hax hbx
      rw [hu.1 a x, hu.1 b x] at htri
      exact htri.trans (max_le (hxa.resolve_left (Ne.symm hax))
        (hxb.resolve_left (Ne.symm hbx)))

theorem treeClosure_is_clade (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : IsClade u (treeClosure u C) := by
  classical
  by_cases hC : HasPair C
  · intro a ha b hb hab x hx y hy
    have hint := treeClosure_internal_bound u hu hC ha hb hab
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    have hfar : height u C hC < u x y := by
      by_contra h
      have hxy_le : u x y ≤ height u C hC := le_of_not_gt h
      apply hy
      apply (mem_treeClosure_iff u hC y).2
      intro c hc
      by_cases hcy : c = y
      · exact Or.inl hcy
      · right
        by_cases hcx : c = x
        · subst c
          exact hxy_le
        · have hnear := ((mem_treeClosure_iff u hC x).1 hx c hc).resolve_left hcx
          have htri := hu.2 c y x hcy hcx hxy.symm
          rw [hu.1 y x] at htri
          exact htri.trans (max_le hnear hxy_le)
    exact lt_of_le_of_lt hint hfar
  · have heq : treeClosure u C = C := by simp [treeClosure, hC]
    rw [heq]
    intro a ha b hb hab
    exact False.elim (hC ⟨a, ha, b, hb, hab⟩)

theorem treeClosure_minimal (u : Dissimilarity X) {C D : Finset X}
    (hD : IsClade u D) (hCD : C ⊆ D) : treeClosure u C ⊆ D := by
  classical
  by_cases hC : HasPair C
  · intro y hy
    by_contra hyD
    rcases height_attained u hC with ⟨a, ha, b, hb, hab, heq⟩
    have hay : a ≠ y := fun e => hyD (e ▸ hCD ha)
    have hbound := ((mem_treeClosure_iff u hC y).1 hy a ha).resolve_left hay
    have hstrict := hD a (hCD ha) b (hCD hb) hab a (hCD ha) y hyD
    linarith
  · simpa [treeClosure, hC] using hCD

theorem treeClosure_mono (u : Dissimilarity X) (hu : IsUltrametric u)
    {C D : Finset X} (hCD : C ⊆ D) : treeClosure u C ⊆ treeClosure u D := by
  apply treeClosure_minimal u (treeClosure_is_clade u hu D)
  exact hCD.trans (treeClosure_extensive u D)

theorem treeClosure_idempotent (u : Dissimilarity X) (hu : IsUltrametric u)
    (C : Finset X) : treeClosure u (treeClosure u C) = treeClosure u C := by
  apply Finset.Subset.antisymm
  · exact treeClosure_minimal u (treeClosure_is_clade u hu C) (Finset.Subset.refl _)
  · exact treeClosure_extensive u _

theorem hullClosure_mono (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C D : Finset X} (hCD : C ⊆ D) :
    hullClosure U C ⊆ hullClosure U D := by
  intro x hx
  apply (mem_hullClosure_iff U D x).2
  intro j
  exact treeClosure_mono (U j) (hU j) hCD ((mem_hullClosure_iff U C x).1 hx j)

theorem hullClosure_idempotent (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U (hullClosure U C) = hullClosure U C := by
  apply Finset.Subset.antisymm
  · intro x hx
    apply (mem_hullClosure_iff U C x).2
    intro j
    have hsub : hullClosure U C ⊆ treeClosure (U j) C := by
      intro y hy
      exact (mem_hullClosure_iff U C y).1 hy j
    have hmem := (mem_hullClosure_iff U (hullClosure U C) x).1 hx j
    have hmem' := treeClosure_mono (U j) (hU j) hsub hmem
    simpa only [treeClosure_idempotent (U j) (hU j) C] using hmem'
  · exact hullClosure_extensive U _

theorem realizable_iff_hullClosure (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔ hullClosure U C = C := by
  rw [realizable_iff_canonical U hC, canonical_clade_iff U hC]
  constructor
  · intro h
    apply Finset.Subset.antisymm
    · intro y hy
      by_contra hyC
      rcases hC with ⟨x, hx, b, hb, hxb⟩
      have hC : HasPair C := ⟨x, hx, b, hb, hxb⟩
      rcases h x hx y hyC with ⟨j, hj⟩
      have hmem := (mem_hullClosure_iff U C y).1 hy j
      have hbound := (mem_treeClosure_iff_anchor (U j) (hU j) hC hx hyC).1 hmem
      exact (not_lt_of_ge hbound) hj
    · exact hullClosure_extensive U C
  · intro heq x hx y hy
    by_contra h
    have hmem : y ∈ hullClosure U C := by
      apply (mem_hullClosure_iff U C y).2
      intro j
      apply (mem_treeClosure_iff_anchor (U j) (hU j) hC hx hy).2
      exact le_of_not_gt (fun hj => h ⟨j, hj⟩)
    rw [heq] at hmem
    exact hy hmem

theorem closure_eq_iff_intersection (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (C : Finset X) :
    hullClosure U C = C ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  constructor
  · intro h
    refine ⟨fun j => treeClosure (U j) C, fun j => treeClosure_is_clade (U j) (hU j) C, ?_⟩
    intro x
    simpa only [h] using (mem_hullClosure_iff U C x)
  · rintro ⟨D, hD, hCD⟩
    apply Finset.Subset.antisymm
    · intro x hx
      apply (hCD x).2
      intro j
      have hsub : C ⊆ D j := fun y hy => (hCD y).1 hy j
      exact treeClosure_minimal (U j) (hD j) hsub ((mem_hullClosure_iff U C x).1 hx j)
    · exact hullClosure_extensive U C

theorem clade_hull_characterization (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔
      ∃ D : I → Finset X, (∀ j, IsClade (U j) (D j)) ∧
        ∀ x, x ∈ C ↔ ∀ j, x ∈ D j := by
  rw [realizable_iff_hullClosure U hU hC, closure_eq_iff_intersection U hU C]

theorem realizability_topology_invariant (U V : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hV : ∀ j, IsUltrametric (V j))
    (hUV : ∀ j D, IsClade (U j) D ↔ IsClade (V j) D)
    {C : Finset X} (hC : HasPair C) :
    (∃ weights, IsClade (tropical U weights) C) ↔ (∃ weights, IsClade (tropical V weights) C) := by
  rw [clade_hull_characterization U hU hC, clade_hull_characterization V hV hC]
  constructor
  · rintro ⟨D, hD, heq⟩
    exact ⟨D, fun j => (hUV j (D j)).1 (hD j), heq⟩
  · rintro ⟨D, hD, heq⟩
    exact ⟨D, fun j => (hUV j (D j)).2 (hD j), heq⟩

theorem clade_in_hull_iff (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (hC : HasPair C) :
    (∃ w, InHull U w ∧ IsClade w C) ↔ hullClosure U C = C := by
  rw [← realizable_iff_hullClosure U hU hC]
  constructor
  · rintro ⟨w, ⟨weights, weightCondition⟩, hcl⟩
    refine ⟨weights, ?_⟩
    intro a ha b hb hab x hx y hy
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    rw [← weightCondition a b hab, ← weightCondition x y hxy]
    exact hcl a ha b hb hab x hx y hy
  · rintro ⟨weights, weightCondition⟩
    exact ⟨tropical U weights, ⟨weights, fun _ _ _ => rfl⟩, weightCondition⟩

end CladeClosure
