import ScoreDistribution.Defs

namespace ScoreDistribution
open scoped BigOperators

@[simp] theorem leaves_nonempty (t : Tree) : (leaves t).Nonempty := by
  induction t with
  | leaf a => simp [leaves]
  | fork l r ihl ihr => exact ihl.mono Finset.subset_union_left

theorem geneForks_valid (g : Tree) : ValidProfile (geneForks g) := by
  induction g with
  | leaf a => simp [ValidProfile, geneForks]
  | fork l r ihl ihr =>
      intro p hp
      simp only [geneForks, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact ⟨leaves_nonempty l, leaves_nonempty r⟩
      · exact ihl p hp
      · exact ihr p hp

theorem geneProfile_valid (genes : List Tree) : ValidProfile (geneProfile genes) := by
  intro p hp
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hp
  exact geneForks_valid g p hg

theorem geneForks_present (g : Tree) (C : Finset ℕ) (hg : leaves g ⊆ C) :
    Present (geneForks g) C := by
  induction g with
  | leaf a => simp [Present, geneForks]
  | fork l r ihl ihr =>
      intro p hp
      simp only [geneForks, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact hg
      · exact ihl (Finset.subset_union_left.trans hg) p hp
      · exact ihr (Finset.subset_union_right.trans hg) p hp

theorem geneProfile_present (genes : List Tree) (C : Finset ℕ)
    (h : ∀ g ∈ genes, leaves g ⊆ C) : Present (geneProfile genes) C := by
  intro p hp
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.mp hp
  exact geneForks_present g C (h g hg) p hp

theorem no_two_sides {U A B : Finset ℕ} (hU : U.Nonempty)
    (hd : Disjoint A B) (hA : U ⊆ A) : ¬U ⊆ B := by
  intro hB
  obtain ⟨u, hu⟩ := hU
  exact Finset.disjoint_left.mp hd (hA hu) (hB hu)

theorem cluster_subset {t : Tree} {C : Finset ℕ} (h : C ∈ clusters t) : C ⊆ leaves t := by
  induction t with
  | leaf a =>
      have heq : C = {a} := by simpa [clusters] using h
      simp [heq, leaves]
  | fork l r ihl ihr =>
      simp only [clusters, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact Finset.Subset.refl _
      · exact (ihl h).trans Finset.subset_union_left
      · exact (ihr h).trans Finset.subset_union_right

theorem cluster_mass_zero (t : Tree) (U : Finset ℕ) (hU : ¬U ⊆ leaves t) :
    ((clusters t).map fun C => bit (U ⊆ C)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx
  have hn : ¬U ⊆ C := fun h => hU (h.trans (cluster_subset hC))
  simp [bit, hn]

/-- LCA address length is exactly the number of strict containing species clades. -/
theorem lca_depth (t : Tree) (ht : WellFormed t) (U : Finset ℕ)
    (hne : U.Nonempty) (hU : U ⊆ leaves t) :
    ((lca t U).length : ℤ) =
      ((properClusters t).map fun C => bit (U ⊆ C)).sum := by
  induction t generalizing U with
  | leaf a => simp [lca, properClusters]
  | fork l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := ht
      by_cases hL : U ⊆ leaves l
      · have hR : ¬U ⊆ leaves r := no_two_sides hne hd hL
        have hz := cluster_mass_zero r U hR
        have hn := ihl hl U hne hL
        cases l <;> simp_all [lca, properClusters, clusters, leaves, bit,
          List.map_append, List.sum_append, List.map_cons, List.sum_cons] <;> omega
      · by_cases hR : U ⊆ leaves r
        · have hz := cluster_mass_zero l U hL
          have hn := ihr hr U hne hR
          cases r <;> simp_all [lca, properClusters, clusters, leaves, bit,
            List.map_append, List.sum_append, List.map_cons, List.sum_cons] <;> omega
        · have hzL := cluster_mass_zero l U hL
          have hzR := cluster_mass_zero r U hR
          simp [lca, hL, hR, properClusters, List.map_append, List.sum_append, hzL, hzR]

theorem sep_inside {A B : Finset ℕ} {p : GeneFork} (h : sep A B p) :
    parentSupport p ⊆ A ∪ B := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Finset.union_subset_union h1 h2
  · exact Finset.union_subset (h1.trans Finset.subset_union_right)
      (h2.trans Finset.subset_union_left)

theorem specs_outside (t : Tree) (p : GeneFork) (h : ¬parentSupport p ⊆ leaves t) :
    specs t p = 0 := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
      have hL : ¬parentSupport p ⊆ leaves l := fun hL => h (hL.trans Finset.subset_union_left)
      have hR : ¬parentSupport p ⊆ leaves r := fun hR => h (hR.trans Finset.subset_union_right)
      have hs : ¬sep (leaves l) (leaves r) p := fun hs => h (sep_inside hs)
      simp [specs, bit, hs, ihl hL, ihr hR]

/-- The unique separating species split exists exactly for a speciation gene vertex. -/
theorem specs_lca (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    specs t p = 1 - lcaDup t p := by
  induction t generalizing p with
  | leaf a => simp [specs, lcaDup, lca, bit]
  | fork l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := ht
      obtain ⟨hU, hV⟩ := hp
      have hUnot : p.1 ⊆ leaves l → ¬p.1 ⊆ leaves r := no_two_sides hU hd
      have hVnot : p.2 ⊆ leaves l → ¬p.2 ⊆ leaves r := no_two_sides hV hd
      by_cases hL : parentSupport p ⊆ leaves l
      · have huL := (Finset.union_subset_iff.mp hL).1
        have hvL := (Finset.union_subset_iff.mp hL).2
        have huR := hUnot huL
        have hvR := hVnot hvL
        have hR : ¬parentSupport p ⊆ leaves r := by
          simpa [parentSupport, Finset.union_subset_iff, huR] 
        have hz := specs_outside r p hR
        simpa [specs, sep, bit, lcaDup, lca, hL, huL, hvL, huR, hvR, hz] using
          ihl hl p ⟨hU, hV⟩ hL
      · by_cases hR : parentSupport p ⊆ leaves r
        · have huR := (Finset.union_subset_iff.mp hR).1
          have hvR := (Finset.union_subset_iff.mp hR).2
          have huL : ¬p.1 ⊆ leaves l := fun h => hUnot h huR
          have hvL : ¬p.2 ⊆ leaves l := fun h => hVnot h hvR
          have hz := specs_outside l p hL
          simpa [specs, sep, bit, lcaDup, lca, hL, hR, huL, hvL, huR, hvR, hz] using
            ihr hr p ⟨hU, hV⟩ hR
        · have hzL := specs_outside l p hL
          have hzR := specs_outside r p hR
          by_cases huL : p.1 ⊆ leaves l <;> by_cases huR : p.1 ⊆ leaves r <;>
            by_cases hvL : p.2 ⊆ leaves l <;> by_cases hvR : p.2 ⊆ leaves r <;>
            simp_all [specs, lcaDup, lca, sep, bit, parentSupport, Finset.union_subset_iff]

/-- Telescoping the location indicator does not assume a reconciliation oracle. -/
theorem dup_telescope (t : Tree) (p : GeneFork) :
    dupSigned t p = bit (parentSupport p ⊆ leaves t) - specs t p := by
  induction t with
  | leaf a => simp [dupSigned, specs, leaves]
  | fork l r ihl ihr =>
      simp only [dupSigned, rootDup, specs, leaves, ihl, ihr]
      by_cases hp : parentSupport p ⊆ leaves l ∪ leaves r <;>
        simp only [bit, hp, if_true, if_false] <;> omega

theorem duplication_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    dupSigned t p = lcaDup t p := by
  rw [dup_telescope, specs_lca t ht p hp hin]
  simp [bit, hin]

theorem crossing_identity (C : Finset ℕ) (p : GeneFork) :
    crossing C p = bit (p.1 ⊆ C) + bit (p.2 ⊆ C) - 2 * bit (parentSupport p ⊆ C) := by
  by_cases hU : p.1 ⊆ C <;> by_cases hV : p.2 ⊆ C <;>
    simp [crossing, bit, parentSupport, Finset.union_subset_iff, hU, hV]

theorem loss_telescope (t : Tree) (p : GeneFork) :
    lossSigned t p = ((properClusters t).map fun C => crossing C p).sum - 2 * specs t p := by
  induction t with
  | leaf a => simp [lossSigned, properClusters, specs]
  | fork l r ihl ihr =>
      simp only [lossSigned, rootLoss, properClusters, List.map_append, List.sum_append,
        specs, ihl, ihr]
      cases l <;> cases r <;>
        simp only [clusters, properClusters, leaves, List.map_cons, List.sum_cons,
          List.map_append, List.sum_append] <;> ring

theorem sum_crossing (cs : List (Finset ℕ)) (p : GeneFork) :
    (cs.map fun C => crossing C p).sum =
      (cs.map fun C => bit (p.1 ⊆ C)).sum +
      (cs.map fun C => bit (p.2 ⊆ C)).sum -
      2 * (cs.map fun C => bit (parentSupport p ⊆ C)).sum := by
  induction cs with
  | nil => simp
  | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, crossing_identity]
      ring

/-- Exact standard LCA loss score, with each family born at its root LCA. -/
theorem loss_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    lossSigned t p = lcaLoss t p := by
  have hU : p.1 ⊆ leaves t := (Finset.union_subset_iff.mp hin).1
  have hV : p.2 ⊆ leaves t := (Finset.union_subset_iff.mp hin).2
  have hP : (parentSupport p).Nonempty := hp.1.mono Finset.subset_union_left
  rw [loss_telescope, sum_crossing, ← lca_depth t ht p.1 hp.1 hU,
    ← lca_depth t ht p.2 hp.2 hV, ← lca_depth t ht (parentSupport p) hP hin,
    specs_lca t ht p hp hin]
  rfl

@[simp] theorem bit_nonneg (P : Prop) [Decidable P] : 0 ≤ bit P := by
  unfold bit
  split_ifs <;> omega

theorem local_pair_nonneg (A B : Finset ℕ) (hd : Disjoint A B)
    (p : GeneFork) (hp : ValidFork p) : 0 ≤ rootDup A B p ∧ 0 ≤ rootLoss A B p := by
  have hu := no_two_sides hp.1 hd
  have hv := no_two_sides hp.2 hd
  have hUA : p.1 ⊆ A → p.1 ⊆ A ∪ B := fun h => h.trans Finset.subset_union_left
  have hUB : p.1 ⊆ B → p.1 ⊆ A ∪ B := fun h => h.trans Finset.subset_union_right
  have hVA : p.2 ⊆ A → p.2 ⊆ A ∪ B := fun h => h.trans Finset.subset_union_left
  have hVB : p.2 ⊆ B → p.2 ⊆ A ∪ B := fun h => h.trans Finset.subset_union_right
  by_cases hU : p.1 ⊆ A ∪ B <;> by_cases hV : p.2 ⊆ A ∪ B <;>
    by_cases hUA' : p.1 ⊆ A <;> by_cases hUB' : p.1 ⊆ B <;>
    by_cases hVA' : p.2 ⊆ A <;> by_cases hVB' : p.2 ⊆ B <;>
    simp_all [rootDup, rootLoss, crossing, sep, parentSupport, bit, Finset.union_subset_iff]

theorem local_nonneg (A B : Finset ℕ) (hd : Disjoint A B)
    (F : Profile) (hF : ValidProfile F) : 0 ≤ localDup A B F ∧ 0 ≤ localLoss A B F := by
  constructor
  · apply List.sum_nonneg
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact (local_pair_nonneg A B hd p (hF p hp)).1
  · apply List.sum_nonneg
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact (local_pair_nonneg A B hd p (hF p hp)).2

theorem leaf_nonneg (a : ℕ) (F : Profile) : 0 ≤ leafDup a F := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
  exact bit_nonneg _

theorem score_signed (t : Tree) (ht : WellFormed t) (F : Profile) (hF : ValidProfile F) :
    ((score F t).1 : ℤ) = (F.map (dupSigned t)).sum ∧
    ((score F t).2 : ℤ) = (F.map (lossSigned t)).sum := by
  induction t with
  | leaf a =>
      constructor
      · simpa [score, dupSigned, leafDup] using Int.toNat_of_nonneg (leaf_nonneg a F)
      · simp [score, lossSigned]
  | fork l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := ht
      obtain ⟨hDL, hLL⟩ := ihl hl
      obtain ⟨hDR, hLR⟩ := ihr hr
      obtain ⟨hD, hE⟩ := local_nonneg (leaves l) (leaves r) hd F hF
      have sumD (ps : Profile) : (ps.map (dupSigned (.fork l r))).sum =
          localDup (leaves l) (leaves r) ps + (ps.map (dupSigned l)).sum +
            (ps.map (dupSigned r)).sum := by
        unfold localDup
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [dupSigned]
          omega
      have sumL (ps : Profile) : (ps.map (lossSigned (.fork l r))).sum =
          localLoss (leaves l) (leaves r) ps + (ps.map (lossSigned l)).sum +
            (ps.map (lossSigned r)).sum := by
        unfold localLoss
        induction ps with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [lossSigned]
          omega
      simp only [score, Nat.cast_add]
      rw [Int.toNat_of_nonneg hD, Int.toNat_of_nonneg hE, hDL, hDR, hLL, hLR, sumD F, sumL F]
      exact ⟨rfl, rfl⟩

/-- Both histogram exponents equal the independently defined standard LCA costs. -/
theorem score_lca (t : Tree) (ht : WellFormed t) (F : Profile)
    (hF : ValidProfile F) (hin : Present F (leaves t)) :
    ((score F t).1 : ℤ) = (F.map (lcaDup t)).sum ∧
    ((score F t).2 : ℤ) = (F.map (lcaLoss t)).sum := by
  obtain ⟨hD, hL⟩ := score_signed t ht F hF
  constructor
  · rw [hD]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact duplication_bridge t ht p (hF p hp) (hin p hp)
  · rw [hL]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact loss_bridge t ht p (hF p hp) (hin p hp)

end ScoreDistribution
