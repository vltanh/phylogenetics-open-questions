import CladeClosure.Closure

namespace CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

theorem isClade_of_not_hasPair (u : Dissimilarity X) {C : Finset X}
    (hC : ¬HasPair C) : IsClade u C := by
  intro a ha b hb hab
  exact False.elim (hC ⟨a, ha, b, hb, hab⟩)

theorem input_clade_realizable (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) {C : Finset X} (j : I)
    (hj : IsClade (U j) C) : ∃ weights, IsClade (tropical U weights) C := by
  by_cases hC : HasPair C
  · apply (realizable_iff_hullClosure U hU hC).2
    apply Finset.Subset.antisymm
    · intro x hx
      exact treeClosure_minimal (U j) hj (Finset.Subset.refl C)
        ((mem_hullClosure_iff U C x).1 hx j)
    · exact hullClosure_extensive U C
  · exact ⟨fun _ => 0, isClade_of_not_hasPair _ hC⟩

theorem coatom_input_of_realizable (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (a : X)
    (h : ∃ weights, IsClade (tropical U weights) (coatom a)) :
    ∃ j, IsClade (U j) (coatom a) := by
  classical
  by_cases hC : HasPair (coatom a)
  · have hclose := (realizable_iff_hullClosure U hU hC).1 h
    have hj : ∃ j, a ∉ treeClosure (U j) (coatom a) := by
      by_contra hh
      have hm : a ∈ hullClosure U (coatom a) := by
        apply (mem_hullClosure_iff U (coatom a) a).2
        intro j
        by_contra hnot
        exact hh ⟨j, hnot⟩
      rw [hclose] at hm
      simpa [coatom] using hm
    rcases hj with ⟨j, hj⟩
    have heq : treeClosure (U j) (coatom a) = coatom a := by
      apply Finset.Subset.antisymm
      · intro x hx
        have hxa : x ≠ a := fun e => hj (e ▸ hx)
        simpa [coatom] using hxa
      · exact treeClosure_extensive (U j) (coatom a)
    refine ⟨j, ?_⟩
    rw [← heq]
    exact treeClosure_is_clade (U j) (hU j) (coatom a)
  · obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨j, isClade_of_not_hasPair _ hC⟩

theorem universal_iff_coatoms (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) :
    (∀ C : Finset X, ∃ weights, IsClade (tropical U weights) C) ↔
      ∀ a : X, ∃ j, IsClade (U j) (coatom a) := by
  constructor
  · intro h a
    exact coatom_input_of_realizable U hU a (h (coatom a))
  · intro h C
    by_cases hC : HasPair C
    · apply (realizable_iff_hullClosure U hU hC).2
      apply Finset.Subset.antisymm
      · intro y hy
        by_contra hyC
        rcases h y with ⟨j, hj⟩
        have hsub : C ⊆ coatom y := by
          intro x hx
          have hxy : x ≠ y := fun e => hyC (e ▸ hx)
          simpa [coatom] using hxy
        have hmem := treeClosure_minimal (U j) hj hsub
          ((mem_hullClosure_iff U C y).1 hy j)
        simpa [coatom] using hmem
      · exact hullClosure_extensive U C
    · exact ⟨fun _ => 0, isClade_of_not_hasPair _ hC⟩

theorem exists_third_of_card (hcard : 3 ≤ Fintype.card X) (a b : X) :
    ∃ c : X, c ≠ a ∧ c ≠ b := by
  by_contra h
  have hsub : (Finset.univ : Finset X) ⊆ {a, b} := by
    intro c _
    by_cases hca : c = a
    · simp [hca]
    · by_cases hcb : c = b
      · simp [hcb]
      · exact False.elim (h ⟨c, hca, hcb⟩)
  have hc := Finset.card_le_card hsub
  have htwo : ({a, b} : Finset X).card ≤ 2 := by
    by_cases hab : a = b <;> simp [hab]
  have hle : Fintype.card X ≤ 2 := by
    simpa only [Finset.card_univ] using hc.trans htwo
  omega

theorem distinct_coatoms_incompatible (u : Dissimilarity X) (hu : IsUltrametric u)
    (hcard : 3 ≤ Fintype.card X) {a b : X} (hab : a ≠ b) :
    ¬(IsClade u (coatom a) ∧ IsClade u (coatom b)) := by
  rcases exists_third_of_card hcard a b with ⟨c, hca, hcb⟩
  rintro ⟨ha, hb⟩
  have hba : b ∈ coatom a := by simp [coatom, hab.symm]
  have hab' : a ∈ coatom b := by simp [coatom, hab]
  have hca' : c ∈ coatom a := by simp [coatom, hca]
  have hcb' : c ∈ coatom b := by simp [coatom, hcb]
  have h₁ := ha b hba c hca' hcb.symm c hca' a (by simp [coatom])
  have h₂ := hb a hab' c hcb' hca.symm c hcb' b (by simp [coatom])
  rw [hu.1 b c] at h₁
  rw [hu.1 a c] at h₂
  linarith

theorem universal_card_lower (U : I → Dissimilarity X)
    (hU : ∀ j, IsUltrametric (U j)) (hcard : 3 ≤ Fintype.card X)
    (h : ∀ C : Finset X, ∃ weights, IsClade (tropical U weights) C) :
    Fintype.card X ≤ Fintype.card I := by
  classical
  have hcoat := (universal_iff_coatoms U hU).1 h
  choose f hf using hcoat
  apply Fintype.card_le_of_injective f
  intro a b hab
  by_contra hne
  have ha := hf a
  have hb := hf b
  rw [← hab] at hb
  exact distinct_coatoms_incompatible (U (f a)) (hU (f a)) hcard hne ⟨ha, hb⟩

theorem cladeMetric_ultrametric (C : Finset X) : IsUltrametric (cladeMetric C) := by
  constructor
  · intro a b
    simp [cladeMetric, and_comm]
  · intro a b c _ _ _
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hc : c ∈ C <;>
      norm_num [cladeMetric, ha, hb, hc]

theorem cladeMetric_clade (C : Finset X) : IsClade (cladeMetric C) C := by
  intro a ha b hb _ x hx y hy
  norm_num [cladeMetric, ha, hb, hx, hy]

theorem coatomMetric_ultrametric (i : X) : IsUltrametric (coatomMetric i) := by
  constructor
  · intro a b
    simp [coatomMetric, or_comm]
  · intro a b c _ _ _
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hc : c = i <;>
      norm_num [coatomMetric, ha, hb, hc]

theorem universal_formula [Nonempty X] (C : Finset X) (a b : X) :
    tropical coatomMetric (universalWeights C) a b = cladeMetric C a b := by
  apply le_antisymm
  · apply finiteMax_le
    intro i
    by_cases hi : i ∈ C <;> by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
      by_cases hai : a = i <;> by_cases hbi : b = i <;>
      simp_all [universalWeights, coatomMetric, cladeMetric] <;> norm_num at *
  · unfold tropical
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · have h := le_finiteMax (fun i => universalWeights C i + coatomMetric i a b) a
        norm_num [universalWeights, coatomMetric, cladeMetric, ha, hb] at h ⊢
        linarith
      · have h := le_finiteMax (fun i => universalWeights C i + coatomMetric i a b) b
        norm_num [universalWeights, coatomMetric, cladeMetric, ha, hb] at h ⊢
        linarith
    · have h := le_finiteMax (fun i => universalWeights C i + coatomMetric i a b) a
      norm_num [universalWeights, coatomMetric, cladeMetric, ha] at h ⊢
      linarith

theorem universal_family [Nonempty X] (C : Finset X) :
    IsClade (tropical coatomMetric (universalWeights C)) C := by
  have heq : tropical coatomMetric (universalWeights C) = cladeMetric C := by
    funext a b
    exact universal_formula C a b
  rw [heq]
  exact cladeMetric_clade C

theorem two_tree_formula (U : Bool → Dissimilarity X) (weights : Bool → ℝ) (a b : X) :
    tropical U weights a b = max (weights false + U false a b) (weights true + U true a b) := by
  apply le_antisymm
  · apply finiteMax_le
    intro j
    cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finiteMax (fun j => weights j + U j a b) false)
      (le_finiteMax (fun j => weights j + U j a b) true)

theorem disjoint_clades_not_simultaneous {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    ¬∃ weights : Bool → ℝ,
      IsClade (tropical (fun j => if j then cladeMetric D else cladeMetric C) weights) C ∧
      IsClade (tropical (fun j => if j then cladeMetric D else cladeMetric C) weights) D := by
  rcases hC with ⟨a, ha, b, hb, hab⟩
  rcases hD with ⟨c, hc, d, hd, hcd⟩
  have hdj := Finset.disjoint_left.1 hdisj
  have haD : a ∉ D := fun h => hdj ha h
  have hbD : b ∉ D := fun h => hdj hb h
  have hcC : c ∉ C := fun h => hdj h hc
  have hdC : d ∉ C := fun h => hdj h hd
  rintro ⟨weights, h₁, h₂⟩
  have hs := h₁ a ha b hb hab a ha c hcC
  have ht := h₂ c hc d hd hcd c hc a haD
  have hs' : max (weights false + 1) (weights true + 2) <
      max (weights false + 2) (weights true + 2) := by
    simpa [two_tree_formula, cladeMetric, ha, hb, hc, hd, haD, hbD, hcC, hdC] using hs
  have ht' : max (weights false + 2) (weights true + 1) <
      max (weights false + 2) (weights true + 2) := by
    simpa [two_tree_formula, cladeMetric, ha, hb, hc, hd, haD, hbD, hcC, hdC] using ht
  rcases le_total (weights false) (weights true) with hle | hle
  · have h₁ : weights false + 1 ≤ weights true + 2 := by linarith
    have h₂ : weights false + 2 ≤ weights true + 2 := by linarith
    rw [max_eq_right h₁, max_eq_right h₂] at hs'
    exact lt_irrefl _ hs'
  · have h₁ : weights true + 1 ≤ weights false + 2 := by linarith
    have h₂ : weights true + 2 ≤ weights false + 2 := by linarith
    rw [max_eq_left h₁, max_eq_left h₂] at ht'
    exact lt_irrefl _ ht'

theorem disjoint_clade_obstruction {C D : Finset X}
    (hC : HasPair C) (hD : HasPair D) (hdisj : Disjoint C D) :
    let U : Bool → Dissimilarity X := fun j => if j then cladeMetric D else cladeMetric C
    (∃ weights, IsClade (tropical U weights) C) ∧ (∃ weights, IsClade (tropical U weights) D) ∧
      ¬∃ weights, IsClade (tropical U weights) C ∧ IsClade (tropical U weights) D := by
  dsimp only
  have hU : ∀ j : Bool, IsUltrametric (if j then cladeMetric D else cladeMetric C) := by
    intro j
    cases j
    · exact cladeMetric_ultrametric C
    · exact cladeMetric_ultrametric D
  refine ⟨input_clade_realizable _ hU false (cladeMetric_clade C),
    input_clade_realizable _ hU true (cladeMetric_clade D), ?_⟩
  exact disjoint_clades_not_simultaneous hC hD hdisj

end CladeClosure
