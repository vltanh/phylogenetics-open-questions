module

public import FoldingGap.CombDefs
public import FoldingGap.Preimage

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Span

variable (b : Span)

theorem mixed (i : b.Index) : b.comb.Mixed i := by
  apply one_lt_card.mpr
  exact ⟨b.z,by simp [comb,z],b.o,by simp [comb,o],by simp [z,o]⟩

theorem distinct (i : b.Index) : (b.comb.buds i).Nodup := by
  simp only [comb]
  split <;> simp [z,o]

theorem sequence (i j : b.Index) : j ∈ b.comb.branch i ↔ i.val = j.val + 1 := by
  simp only [comb,prev]
  split
  · simp; omega
  · rw [mem_singleton,Fin.ext_iff]; dsimp; omega

theorem support (i : b.Index) (a : b.Label) :
    a ∈ b.comb.colors i ↔ a ∈ b.comb.buds i ∨ ∃ j ∈ b.comb.branch i, a ∈ b.comb.colors j := by
  have h := b.species
  by_cases p : i.val = 0
  · simp [comb,p,z,o,Fin.ext_iff]
    split <;> omega
  · simp [comb,p]
    simp [single,prev,Fin.ext_iff]
    split_ifs <;> omega

theorem binary : b.comb.full := by
  intro i
  unfold Gene.degree
  simp only [comb]
  split <;> simp

theorem good : b.comb.Good := by
  have s := b.species
  have g := b.genes
  constructor
  · exact (Fintype.card_fin _).symm ▸ s
  · ext a
    simp [comb,last]
    split <;> omega
  · intro i e
    rw [b.sequence] at e
    change i.val = b.g - 2 + 1 at e
    omega
  · intro j ne
    have u : j.val ≠ b.g - 2 := fun eq => ne (Fin.ext eq)
    let i : b.Index := ⟨j.val+1,by omega⟩
    refine ⟨i,(b.sequence i j).mpr rfl,fun k e => Fin.ext ((b.sequence k j).mp e)⟩
  · intro i j e
    rw [b.sequence] at e
    change b.g - i.val < b.g - j.val
    omega
  · exact fun i => (b.binary i).ge
  · exact fun i => card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (b.mixed i))
  · exact b.support

theorem well : b.comb.well := by
  intro i _
  by_cases p : i.val = 0
  · refine ⟨{b.z},{b.o},Or.inl ⟨b.z,by simp [comb,p],rfl⟩,
      Or.inl ⟨b.o,by simp [comb,p],rfl⟩,?_⟩
    simp [z,o]
  · refine ⟨{b.single i},b.comb.colors (b.prev i),
      Or.inl ⟨b.single i,by simp [comb,p],rfl⟩,
      Or.inr ⟨b.prev i,by simp [comb,p],rfl⟩,?_⟩
    exact fun eq => Gene.single_pure eq.symm (b.mixed _)

theorem gene_count : b.comb.genes = b.g := by
  let c : b.Index := ⟨0,by have := b.species; have := b.genes; omega⟩
  have e (i : b.Index) : (b.comb.buds i).length = 1 + (if i = c then 1 else 0) := by
    simp [comb,c,Fin.ext_iff]
    split <;> simp_all
  simp only [Gene.genes,e,sum_add_distrib]
  simp [Index]
  have := b.species
  have := b.genes
  omega


end Span

end FoldingGap
