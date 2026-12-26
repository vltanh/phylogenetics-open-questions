import Mathlib

/-!
Exact recovery of an arbitrary finite rooted hierarchy from its cophenetic
matrix over any linearly ordered label type with a diagonal zero.
This includes lexicographic variance/mean labels. A hierarchy is a concrete laminar family of nonempty leaf subsets,
containing every singleton and the whole leaf set. Its vertices are these
subsets, so unary vertices are absent. No bound on the number of leaves is used.

The pair ancestor is the explicit intersection of the clusters containing the
pair; a minimum-cardinality witness proves this intersection is a cluster.
Every nonsingleton cluster is then proved to be the ancestor of some distinct
pair. These facts are not recovery assumptions.

The stochastic development supplies the off-diagonal matrix R and the strict
height increase along proper inclusions of internal clusters. This file proves
the full combinatorial reconstruction step from those supplied data.
-/

namespace IndelMoments.TreeTopology

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : Type*} [LinearOrder β] [Zero β]

/-- The leaf-cluster representation of a finite rooted tree without unary
vertices. Distinct intersecting clusters are nested. -/
structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  nonempty : ∀ C ∈ clusters, C.Nonempty
  root_mem : Finset.univ ∈ clusters
  singleton_mem : ∀ a : α, {a} ∈ clusters
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters,
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

namespace Hierarchy

def IsPairAncestor (H : Hierarchy α) (a b : α) (C : Finset α) : Prop :=
  C ∈ H.clusters ∧ a ∈ C ∧ b ∈ C ∧
    ∀ D ∈ H.clusters, a ∈ D → b ∈ D → C ⊆ D

theorem exists_pairAncestor (H : Hierarchy α) (a b : α) :
    ∃ C, H.IsPairAncestor a b C := by
  classical
  let candidates := H.clusters.filter (fun C => a ∈ C ∧ b ∈ C)
  have hne : candidates.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ?_⟩
    exact ⟨H.root_mem, Finset.mem_univ a, Finset.mem_univ b⟩
  obtain ⟨C, hC, hmin⟩ := candidates.exists_min_image Finset.card hne
  obtain ⟨hCH, haC, hbC⟩ := Finset.mem_filter.mp hC
  refine ⟨C, hCH, haC, hbC, ?_⟩
  intro D hDH haD hbD
  rcases H.laminar C hCH D hDH with hCD | hDC | hdis
  · exact hCD
  · have hcard : C.card ≤ D.card :=
      hmin D (Finset.mem_filter.mpr ⟨hDH, haD, hbD⟩)
    have heq : D = C := Finset.eq_of_subset_of_card_le hDC hcard
    simpa [heq]
  · exact False.elim (Finset.disjoint_left.mp hdis haC haD)

def pairAncestor (H : Hierarchy α) (a b : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∀ C ∈ H.clusters, a ∈ C → b ∈ C → x ∈ C)

theorem pairAncestor_spec (H : Hierarchy α) (a b : α) :
    H.IsPairAncestor a b (H.pairAncestor a b) := by
  classical
  obtain ⟨C, hC, ha, hb, hmin⟩ := H.exists_pairAncestor a b
  have heq : H.pairAncestor a b = C := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2 C hC ha hb
    · intro hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro D hD haD hbD
      exact hmin D hD haD hbD hx
  rw [heq]
  exact ⟨hC, ha, hb, hmin⟩

theorem pairAncestor_mem (H : Hierarchy α) (a b : α) :
    H.pairAncestor a b ∈ H.clusters :=
  (H.pairAncestor_spec a b).1

theorem left_mem_pairAncestor (H : Hierarchy α) (a b : α) :
    a ∈ H.pairAncestor a b :=
  (H.pairAncestor_spec a b).2.1

theorem right_mem_pairAncestor (H : Hierarchy α) (a b : α) :
    b ∈ H.pairAncestor a b :=
  (H.pairAncestor_spec a b).2.2.1

theorem pairAncestor_subset (H : Hierarchy α) (a b : α)
    {C : Finset α} (hC : C ∈ H.clusters) (ha : a ∈ C) (hb : b ∈ C) :
    H.pairAncestor a b ⊆ C :=
  (H.pairAncestor_spec a b).2.2.2 C hC ha hb

theorem pairAncestor_card (H : Hierarchy α) {a b : α} (hab : a ≠ b) :
    2 ≤ (H.pairAncestor a b).card := by
  exact Finset.one_lt_card.mpr
    ⟨a, H.left_mem_pairAncestor a b, b, H.right_mem_pairAncestor a b, hab⟩

/-- Every internal vertex has an actual pair of leaves whose least containing
cluster is that vertex. The proof uses a maximal proper subcluster. -/
theorem cluster_pair_witness (H : Hierarchy α) {C : Finset α}
    (hC : C ∈ H.clusters) (hcard : 2 ≤ C.card) :
    ∃ a b : α, a ≠ b ∧ H.pairAncestor a b = C := by
  classical
  obtain ⟨a, ha⟩ := H.nonempty C hC
  let proper := H.clusters.filter (fun A => a ∈ A ∧ A ⊆ C ∧ A ≠ C)
  have hsingle_ne : ({a} : Finset α) ≠ C := by
    intro heq
    have : C.card = 1 := by rw [← heq]; simp
    omega
  have hne : proper.Nonempty := by
    refine ⟨{a}, Finset.mem_filter.mpr ?_⟩
    exact ⟨H.singleton_mem a, Finset.mem_singleton_self a,
      Finset.singleton_subset_iff.mpr ha, hsingle_ne⟩
  obtain ⟨A, hA, hmax⟩ := proper.exists_max_image Finset.card hne
  obtain ⟨hAH, haA, hAC, hAneC⟩ := Finset.mem_filter.mp hA
  have hnot : ¬ C ⊆ A := by
    intro hCA
    exact hAneC (Finset.Subset.antisymm hAC hCA)
  obtain ⟨b, hbC, hbA⟩ : ∃ b ∈ C, b ∉ A := by
    simpa only [Finset.subset_iff, not_forall, not_implies] using hnot
  have hab : a ≠ b := by
    intro heq
    exact hbA (heq ▸ haA)
  refine ⟨a, b, hab, ?_⟩
  let D := H.pairAncestor a b
  have hDH : D ∈ H.clusters := H.pairAncestor_mem a b
  have haD : a ∈ D := H.left_mem_pairAncestor a b
  have hbD : b ∈ D := H.right_mem_pairAncestor a b
  have hDC : D ⊆ C := H.pairAncestor_subset a b hC ha hbC
  have hAD : A ⊆ D := by
    rcases H.laminar A hAH D hDH with hAD | hDA | hdis
    · exact hAD
    · exact False.elim (hbA (hDA hbD))
    · exact False.elim (Finset.disjoint_left.mp hdis haA haD)
  by_contra hneDC
  have hDproper : D ∈ proper :=
    Finset.mem_filter.mpr ⟨hDH, haD, hDC, hneDC⟩
  have hDAcard : D.card ≤ A.card := hmax D hDproper
  have hAD_eq : A = D := Finset.eq_of_subset_of_card_le hAD hDAcard
  exact hbA (hAD_eq.symm ▸ hbD)

/-- Internal heights increase strictly toward descendants. No condition is
placed on singleton heights, so zero-variance pendant edges are allowed. -/
def InternalHeights (H : Hierarchy α) (height : Finset α → β) : Prop :=
  ∀ A ∈ H.clusters, ∀ B ∈ H.clusters,
    2 ≤ A.card → A ⊆ B → A ≠ B → height B < height A

def cophenetic (H : Hierarchy α) (height : Finset α → β) (a b : α) : β :=
  if a = b then 0 else height (H.pairAncestor a b)

theorem height_le_of_subset (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) {A B : Finset α}
    (hA : A ∈ H.clusters) (hB : B ∈ H.clusters)
    (hcard : 2 ≤ A.card) (hAB : A ⊆ B) : height B ≤ height A := by
  by_cases heq : A = B
  · simp [heq]
  · exact le_of_lt (hh A hA B hB hcard hAB heq)

end Hierarchy

/-- A cluster computed solely from an observed off-diagonal matrix and a
threshold. The pivot is included without reading a diagonal entry. -/
def thresholdCluster (R : α → α → β) (a : α) (t : β) : Finset α :=
  Finset.univ.filter (fun b => b = a ∨ t ≤ R a b)

theorem thresholdCluster_eq (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) {C : Finset α}
    (hC : C ∈ H.clusters) (hcard : 2 ≤ C.card) {a : α} (ha : a ∈ C) :
    thresholdCluster (H.cophenetic height) a (height C) = C := by
  classical
  ext b
  simp only [thresholdCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hb)
    · exact ha
    · by_cases heq : a = b
      · simpa [← heq] using ha
      have hlevel : height C ≤ height (H.pairAncestor a b) := by
        simpa [Hierarchy.cophenetic, heq] using hb
      rcases H.laminar (H.pairAncestor a b) (H.pairAncestor_mem a b) C hC
        with hAC | hCA | hdis
      · exact hAC (H.right_mem_pairAncestor a b)
      · by_cases hsame : C = H.pairAncestor a b
        · exact hsame.symm ▸ H.right_mem_pairAncestor a b
        · have hlt := hh C hC (H.pairAncestor a b)
            (H.pairAncestor_mem a b) hcard hCA hsame
          exact False.elim (not_lt_of_ge hlevel hlt)
      · exact False.elim
          (Finset.disjoint_left.mp hdis (H.left_mem_pairAncestor a b) ha)
  · intro hb
    by_cases heq : b = a
    · exact Or.inl heq
    · right
      have hne : a ≠ b := Ne.symm heq
      have hsub := H.pairAncestor_subset a b hC ha hb
      have hle := H.height_le_of_subset hh (H.pairAncestor_mem a b) hC
        (H.pairAncestor_card hne) hsub
      simpa [Hierarchy.cophenetic, hne] using hle

/-- Explicit reconstruction: singleton clades, together with every cluster
thresholded at the observed value of a distinct leaf pair. -/
def recoverHierarchy (R : α → α → β) : Finset (Finset α) :=
  (Finset.univ.image (fun a : α => ({a} : Finset α))) ∪
    ((Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)).image
      (fun p => thresholdCluster R p.1 (R p.1 p.2)))

/-- The complete rooted hierarchy is identified for an arbitrary finite
number of leaves. There is no supplied clade list in the reconstruction. -/
theorem recoverHierarchy_exact (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) :
    recoverHierarchy (H.cophenetic height) = H.clusters := by
  classical
  ext C
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hs | hp
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
      exact H.singleton_mem a
    · obtain ⟨⟨a,b⟩, hab, hC⟩ := Finset.mem_image.mp hp
      have hne : a ≠ b := (Finset.mem_filter.mp hab).2
      have heq := thresholdCluster_eq H hh (H.pairAncestor_mem a b)
        (H.pairAncestor_card hne) (H.left_mem_pairAncestor a b)
      have hlevel : H.cophenetic height a b = height (H.pairAncestor a b) := by
        simp [Hierarchy.cophenetic, hne]
      simp only [hlevel] at hC
      rw [heq] at hC
      exact hC ▸ H.pairAncestor_mem a b
  · intro hC
    by_cases hcard : 2 ≤ C.card
    · obtain ⟨a, b, hab, heq⟩ := H.cluster_pair_witness hC hcard
      apply Finset.mem_union.mpr
      right
      refine Finset.mem_image.mpr ⟨(a,b), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · have hlevel : H.cophenetic height a b = height C := by
          simp [Hierarchy.cophenetic, hab, heq]
        rw [hlevel]
        apply thresholdCluster_eq H hh hC hcard
        exact heq ▸ H.left_mem_pairAncestor a b
    · obtain ⟨a, ha⟩ := H.nonempty C hC
      have hle : C.card ≤ 1 := by omega
      have hsingle : C = {a} := by
        apply Finset.Subset.antisymm
        · intro b hb
          exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hle) b hb a ha)
        · exact Finset.singleton_subset_iff.mpr ha
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hsingle.symm⟩

/-- Equality of off-diagonal observations forces equality of the whole
leaf-cluster topology; arbitrary diagonal conventions are immaterial. -/
theorem hierarchy_identified (H K : Hierarchy α)
    {h k : Finset α → β} (hH : H.InternalHeights h) (hK : K.InternalHeights k)
    (hR : ∀ a b : α, a ≠ b → H.cophenetic h a b = K.cophenetic k a b) :
    H.clusters = K.clusters := by
  have heq : H.cophenetic h = K.cophenetic k := by
    funext a b
    by_cases hab : a = b
    · simp [Hierarchy.cophenetic, hab]
    · exact hR a b hab
  rw [← recoverHierarchy_exact H hH, ← recoverHierarchy_exact K hK, heq]

/-- The root height is exactly the minimum observed off-diagonal value: it
is a lower bound and is attained by a distinct pair. -/
theorem root_height_is_min (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) :
    (∀ a b : α, a ≠ b → height Finset.univ ≤ H.cophenetic height a b) ∧
      ∃ a b : α, a ≠ b ∧ H.cophenetic height a b = height Finset.univ := by
  constructor
  · intro a b hab
    have hle := H.height_le_of_subset hh (H.pairAncestor_mem a b) H.root_mem
      (H.pairAncestor_card hab) (Finset.subset_univ _)
    simpa [Hierarchy.cophenetic, hab] using hle
  · obtain ⟨a, b, hab, heq⟩ := H.cluster_pair_witness H.root_mem (by simpa using hsize)
    exact ⟨a, b, hab, by simp [Hierarchy.cophenetic, hab, heq]⟩

/-- Two leaves lie in a common proper root clade exactly when their
off-diagonal cophenetic value exceeds the observed root minimum. -/
theorem same_root_branch_iff (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) (a b : α) :
    (a = b ∨ height Finset.univ < H.cophenetic height a b) ↔
      ∃ C ∈ H.clusters, C ≠ Finset.univ ∧ a ∈ C ∧ b ∈ C := by
  constructor
  · intro h
    by_cases hab : a = b
    · refine ⟨{a}, H.singleton_mem a, ?_, Finset.mem_singleton_self a, ?_⟩
      · intro hfull
        have : Fintype.card α = 1 := by
          have := congrArg Finset.card hfull
          simpa using this.symm
        omega
      · simpa [hab]
    · have hlt := h.resolve_left hab
      refine ⟨H.pairAncestor a b, H.pairAncestor_mem a b, ?_,
        H.left_mem_pairAncestor a b, H.right_mem_pairAncestor a b⟩
      intro hfull
      have : H.cophenetic height a b = height Finset.univ := by
        simp [Hierarchy.cophenetic, hab, hfull]
      rw [this] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨C, hC, hproper, ha, hb⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have hAC := H.pairAncestor_subset a b hC ha hb
      have hproperA : H.pairAncestor a b ≠ Finset.univ := by
        intro heq
        have hUC : Finset.univ ⊆ C := by simpa [heq] using hAC
        exact hproper (Finset.Subset.antisymm (Finset.subset_univ _) hUC)
      have hlt := hh (H.pairAncestor a b) (H.pairAncestor_mem a b)
        Finset.univ H.root_mem (H.pairAncestor_card hab)
        (Finset.subset_univ _) hproperA
      simpa [Hierarchy.cophenetic, hab] using hlt

/-- The minimum-height split is an actual partition, including multifurcating
roots. Its classes can therefore be used in recursive reconstruction. -/
theorem root_branch_equivalence (H : Hierarchy α) {height : Finset α → β}
    (hh : H.InternalHeights height) (hsize : 2 ≤ Fintype.card α) :
    Equivalence (fun a b : α => a = b ∨
      height Finset.univ < H.cophenetic height a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact Or.inl rfl
  · intro a b hab
    obtain ⟨C, hC, hproper, ha, hb⟩ :=
      (same_root_branch_iff H hh hsize a b).mp hab
    exact (same_root_branch_iff H hh hsize b a).mpr ⟨C, hC, hproper, hb, ha⟩
  · intro a b c hab hbc
    obtain ⟨A, hA, hproperA, ha, hbA⟩ :=
      (same_root_branch_iff H hh hsize a b).mp hab
    obtain ⟨B, hB, hproperB, hbB, hc⟩ :=
      (same_root_branch_iff H hh hsize b c).mp hbc
    apply (same_root_branch_iff H hh hsize a c).mpr
    rcases H.laminar A hA B hB with hAB | hBA | hdis
    · exact ⟨B, hB, hproperB, hAB ha, hc⟩
    · exact ⟨A, hA, hproperA, ha, hBA hc⟩
    · exact False.elim (Finset.disjoint_left.mp hdis hbA hbB)

end

end IndelMoments.TreeTopology
