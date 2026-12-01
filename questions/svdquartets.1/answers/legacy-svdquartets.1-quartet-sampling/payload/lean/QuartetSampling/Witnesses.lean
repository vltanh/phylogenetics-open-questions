import QuartetSampling.Defs

namespace QuartetSampling
open Finset

@[simp] theorem mem_triple {k : ℕ} (i : Fin k) (x : Taxon k) :
    x ∈ triple i ↔ x.1 = i := by
  rcases x with ⟨a,b⟩
  simp only [triple, Finset.mem_map]
  constructor
  · rintro ⟨j,_,hj⟩
    exact (congrArg Prod.fst hj).symm
  · intro h
    subst a
    exact ⟨b,Finset.mem_univ _,rfl⟩

@[simp] theorem card_triple {k : ℕ} (i : Fin k) : (triple i).card = 3 := by
  simp [triple]

theorem triple_disjoint {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    Disjoint (triple i) (triple j) := by
  simp only [Finset.disjoint_left, mem_triple]
  intro a hi hj
  exact h (hi.symm.trans hj)

@[simp] theorem card_taxa (k : ℕ) : Fintype.card (Taxon k) = 3*k := by
  simp [Taxon, Nat.mul_comm]

@[simp] theorem card_quartets (k : ℕ) : (quartets k).card = (3*k).choose 4 := by
  simp [quartets,Nat.mul_comm]

@[simp] theorem card_witnesses {k : ℕ} (i : Fin k) :
    (witnesses i).card = 3*k - 3 := by
  unfold witnesses quartets
  rw [Finset.card_filter_powersetCard_subset (triple i) Finset.univ 4
    (Finset.subset_univ _) (by simp)]
  simp [Nat.mul_comm]

/-- No quartet can reveal two different pendant resolutions. -/
theorem witnesses_disjoint {k : ℕ} {i j : Fin k} (h : i ≠ j) :
    Disjoint (witnesses i) (witnesses j) := by
  apply Finset.disjoint_left.mpr
  intro q hi hj
  obtain ⟨hq,hi⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hj⟩ := Finset.mem_filter.mp hj
  have hq4 : q.card = 4 := (Finset.mem_powersetCard.mp hq).2
  have hh := Finset.card_le_card (Finset.union_subset hi hj)
  rw [Finset.card_union_of_disjoint (triple_disjoint h), card_triple, card_triple, hq4] at hh
  omega

@[simp] theorem cherry_subset {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    cherry cfg i ⊆ triple i := Finset.erase_subset _ _

@[simp] theorem card_cherry {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    (cherry cfg i).card = 2 := by
  simp [cherry, Finset.card_erase_of_mem]

end QuartetSampling
