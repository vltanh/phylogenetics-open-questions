module

public import AnomalyScore.StartDefs

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {r : X} {b : Votes X} {A B : Finset X}

theorem mem_remaining {a y : X} : y ∈ remaining r a ↔ y ≠ a ∧ y ≠ r := by
  simp [remaining]

theorem mem_targets {a y z : X} :
    z ∈ targets r b a y ↔ z ≠ a ∧ z ≠ r ∧ y ≠ z ∧ b a y z = true := by
  simp only [targets, mem_filter, mem_remaining, and_assoc]

theorem mem_out {z : X} : z ∈ Aᶜ.erase r ↔ z ∉ A ∧ z ≠ r := by
  simp [and_comm]

theorem Passes.outside (h : Passes r b A) {a y : X} (ha : a ∈ A) (hy : y ∈ A)
    (hne : y ≠ a) : Aᶜ.erase r ⊆ targets r b a y := by
  intro z hz
  obtain ⟨hzA, hzr⟩ := mem_out.mp hz
  exact mem_targets.mpr ⟨ne_of_mem_of_not_mem ha hzA |>.symm, hzr,
    ne_of_mem_of_not_mem hy hzA, h.2.2 _ ha _ hy hne _ hz⟩

theorem Passes.bound (h : Passes r b A) (hb : Exclusive b) {a z : X}
    (ha : a ∈ A) (hz : z ∈ Aᶜ.erase r) : (targets r b a z).card < (Aᶜ.erase r).card := by
  apply card_lt_card
  refine ⟨?_, fun hs => (mem_targets.mp (hs hz)).2.2.1 rfl⟩
  intro y hy
  obtain ⟨hya,hyr,_,hzy⟩ := mem_targets.mp hy
  exact mem_out.mpr ⟨fun hm => hb a z y hzy (h.2.2 _ ha _ hm hya _ hz), hyr⟩

/-- `lem:rank` The win-count threshold recovers a passing cluster from any member. -/
theorem candidate_eq (h : Passes r b A) (hb : Exclusive b) {a : X} (ha : a ∈ A) :
    candidate r b a (Aᶜ.erase r).card = A := by
  ext y
  rw [candidate, mem_insert, mem_filter, mem_remaining]
  constructor
  · rintro (rfl | ⟨⟨_,hyr⟩,hc⟩)
    · exact ha
    · by_contra hn
      exact hc.not_gt (h.bound hb ha (mem_out.mpr ⟨hn,hyr⟩))
  · intro hy
    by_cases he : y = a
    · exact Or.inl he
    · exact Or.inr ⟨⟨he,ne_of_mem_of_not_mem hy h.2.1⟩,card_le_card (h.outside ha hy he)⟩

theorem Passes.in_pool (h : Passes r b A) (hb : Exclusive b) : A ∈ pool r b := by
  obtain ⟨a, ha⟩ := h.1
  exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨ne_of_mem_of_not_mem ha h.2.1, mem_univ _⟩,
    mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)), candidate_eq h hb ha⟩⟩

/-- `lem:rank` The finite candidate pool contains every passing set. -/
theorem mem_clusters (hb : Exclusive b) :
    A ∈ clusters r b ↔ A = univ ∨ A = {r} ∨ Passes r b A := by
  rw [clusters, mem_insert, mem_insert, mem_filter, and_iff_right_of_imp (Passes.in_pool · hb)]

theorem Passes.laminar (h : Passes r b A) (g : Passes r b B) (hb : Exclusive b) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_contra! hn
  obtain ⟨y, hy, hyB⟩ := not_subset.mp hn.1
  obtain ⟨z, hz, hzA⟩ := not_subset.mp hn.2.1
  obtain ⟨a, ha, haB⟩ := not_disjoint_iff.mp hn.2.2
  exact hb a y z (h.2.2 a ha y hy (ne_of_mem_of_not_mem haB hyB).symm z
    (mem_out.mpr ⟨hzA, ne_of_mem_of_not_mem hz g.2.1⟩))
    (g.2.2 a haB z hz (ne_of_mem_of_not_mem ha hzA).symm y
      (mem_out.mpr ⟨hyB, ne_of_mem_of_not_mem hy h.2.1⟩))

/-- `lem:tree` Exclusivity of the votes makes the accepted clusters laminar. -/
theorem clusters_tree (r : X) (hb : Exclusive b) : IsHierarchy (clusters r b) := by
  refine ⟨(mem_clusters hb).mpr (.inl rfl), ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = r
    · exact (mem_clusters hb).mpr (.inr (.inl (by rw [hx])))
    · refine (mem_clusters hb).mpr (.inr (.inr ⟨singleton_nonempty _, by simp [Ne.symm hx], ?_⟩))
      intro a ha y hy hne
      exact (hne ((mem_singleton.mp hy).trans (mem_singleton.mp ha).symm)).elim
  · intro A hA
    rcases (mem_clusters hb).mp hA with rfl | rfl | h
    · exact ⟨r, mem_univ _⟩
    · exact singleton_nonempty _
    · exact h.1
  · intro A hA B hB
    rcases (mem_clusters hb).mp hA with rfl | rfl | h
    · exact .inr (.inl (subset_univ _))
    · by_cases hr : r ∈ B
      · exact .inl (singleton_subset_iff.mpr hr)
      · exact .inr (.inr (disjoint_singleton_left.mpr hr))
    rcases (mem_clusters hb).mp hB with rfl | rfl | g
    · exact .inl (subset_univ _)
    · exact .inr (.inr (disjoint_singleton_right.mpr h.2.1))
    · exact h.laminar g hb

/-- `lem:tree` The reconstructed split system is an unrooted tree. -/
theorem scan_tree (r : X) (hb : Exclusive b) : IsUnrootedTree (scan r b) :=
  ⟨_, clusters_tree r hb, rfl⟩

end AnomalyScore
