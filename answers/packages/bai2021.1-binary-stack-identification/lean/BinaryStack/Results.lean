module

public import BinaryStack.Model

public section

open scoped BigOperators

namespace BinaryStack

private theorem sum_degrees {n m : ℕ} (N : Network n m) :
    (∑ v, N.indeg v) = ∑ v, N.outdeg v := by
  simp only [Network.indeg, Network.outdeg, inNeighbors, outNeighbors, Finset.card_filter]
  exact Finset.sum_comm

private theorem indeg_with_root {n m : ℕ} (N : Network n m) (hN : N.valid)
    (hB : N.binary) (v : Vertex m) :
    N.indeg v + (if v = N.root then 1 else 0) = 1 + (if 2 ≤ N.indeg v then 1 else 0) := by
  by_cases hr : v = N.root
  · subst v
    simp [hN.2.1]
  · rcases hN.2.2.2.2 v hr with hTree | hRetic
    · simp [hTree.1, hr]
    · have hi := hB v
      simp [hr, hRetic.1]
      omega

private theorem outdeg_with_leaves {n m : ℕ} (N : Network n m) (hN : N.valid)
    (L : Finset (Vertex m)) (hL : ∀ v, v ∈ L ↔ N.outdeg v = 0)
    (v : Vertex m) :
    N.outdeg v + (if v ∈ L then 2 else 0) + (if 2 ≤ N.indeg v then 1 else 0) = 2 := by
  have ht : v ∈ L ↔ N.outdeg v = 0 := hL v
  by_cases hr : v = N.root
  · subst v
    rcases hN.2.2.1 with ⟨hn, hm⟩ | hd
    · have hleaf : ∃ x, N.leaf x = N.root := by
        subst n
        subst m
        exact ⟨0, Subsingleton.elim _ _⟩
      exact by simp [(hN.2.2.2.1 N.root).2 hleaf, hN.2.1, ht]
    · simp [hd, hN.2.1, ht]
  · rcases hN.2.2.2.2 v hr with ⟨hd, hz | hd'⟩ | ⟨hd, hd'⟩
    · simp [hd, hz, ht]
    · simp [hd, hd', ht]
    · simp [hd, hd', ht]

-- BEGIN COUNT TARGET
/-- A binary network with `m` vertices and `n` leaves has `(m + 1 - 2*n)/2` reticulations. -/
theorem binary_degree_count {n m : ℕ} (N : Network n m) (hN : N.valid)
    (hB : N.binary) : 2 * N.reticulationCount + 2 * n = m + 1 := by
-- END COUNT TARGET
  let L := (Finset.univ : Finset (Fin n)).map N.leaf
  have hL (v : Vertex m) : v ∈ L ↔ N.outdeg v = 0 := by
    simpa [L] using (hN.2.2.2.1 v).symm
  have hI := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => indeg_with_root N hN hB v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Finset.sum_boole] at hI
  have hC : (∑ v : Vertex m, if v ∈ L then 2 else 0) = 2 * n := by
    have hfilter : Finset.univ.filter (· ∈ L) = L := by simp
    rw [Finset.sum_ite, hfilter]
    simp only [Finset.sum_const, L, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hO := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => outdeg_with_leaves N hN L hL v)
  simp only [Finset.sum_add_distrib, hC, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hO
  norm_cast at hI hO
  rw [sum_degrees] at hI
  unfold Network.reticulationCount
  omega

-- BEGIN PROFILE TARGET
/-- Equal full profiles of valid binary networks force equal reticulation counts. -/
theorem equal_reticulation_counts {n m m' : ℕ} (N : Network n m) (M : Network n m')
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (hP : N.profile = M.profile) : N.reticulationCount = M.reticulationCount := by
-- END PROFILE TARGET
  have hm := congrArg Multiset.card hP
  simp [Network.profile] at hm
  have hDN := binary_degree_count N hN bN
  have hDM := binary_degree_count M hM bM
  omega

-- BEGIN TRANSPORT TARGET
/-- The published augmented-profile encoding gives the isomorphism once the collapses are verified. -/
theorem collapse_iso_of_augmented {n m m' c c' : ℕ}
    (N : Network n m) (M : Network n m') (C : Network n c) (D : Network n c')
    (hC : CollapseMatches N C) (hD : CollapseMatches M D)
    (vC : C.valid) (vD : D.valid) (sC : C.stackFree) (sD : D.stackFree)
    (oC : C.orchard) (hP : C.augmented = D.augmented) (rim : ReichlingEncoding) :
    CollapseIso N M := by
-- END TRANSPORT TARGET
  obtain ⟨f, hf, lf⟩ := hC
  obtain ⟨g, hg, lg⟩ := hD
  obtain ⟨e, he, le⟩ := rim C D vC vD sC sD oC hP
  let F := f.trans (e.trans g.symm)
  refine ⟨F, ?_, ?_⟩
  · intro u v
    rw [hf, hg]
    simp only [F, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact if_congr (he (f u) (f v)) rfl rfl
  · intro x
    obtain ⟨u, hu, hf'⟩ := lf x
    obtain ⟨v, hv, hg'⟩ := lg x
    refine ⟨u, hu, ?_⟩
    have he' : F u = v := g.injective (by simp [F, hf', le, hg'])
    simpa only [he'] using hv


namespace OpenGoals

/-- Lemma 1 of the manuscript. -/
def BranchingVectors : Prop :=
  ∀ {n m : ℕ} (N : Network n m), N.valid → N.orchard →
    ∀ u, N.branching u →
      (∃ a b : Fin n, a ≠ b ∧ 0 < N.paths u a ∧ 0 < N.paths u b) ∧
      (∀ v, v ≠ u → ∃ x, N.paths u x ≠ 2 * N.paths v x) ∧
      ∀ v, v ≠ u → N.branching v → N.paths u ≠ N.paths v

/-- The predicted augmented path profiles in the proof of Theorem 2. -/
def PredictedCollapseProfile : Prop :=
  ∀ {n m m' c : ℕ} (N : Network n m) (M : Network n m') (C : Network n c),
    2 ≤ n → N.valid → M.valid → N.binary → M.binary → N.orchard →
    N.profile = M.profile → CollapseMatches M C → C.augmented = predicted N.profile

/-- Theorem 2 of the manuscript with its published encoding premise. -/
def BinaryStackIdentification : Prop :=
  ∀ {n m m' : ℕ} (N : Network n m) (M : Network n m'),
    N.valid → M.valid → N.binary → M.binary → N.orchard →
    N.profile = M.profile → ReichlingEncoding →
    CollapseIso N M ∧ ∃ c : ℕ, ∃ C : Network n c, C.valid ∧ CollapseMatches M C

end OpenGoals

end BinaryStack
