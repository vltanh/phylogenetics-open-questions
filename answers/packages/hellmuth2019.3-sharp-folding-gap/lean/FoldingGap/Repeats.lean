module

public import FoldingGap.Comb

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Span

variable (b : Span)

theorem place (i : b.Index) (a : b.Label) : b.comb.port i a ↔
    (i.val = 0 ∧ a.val ≤ 1) ∨
    (b.g = b.s ∧ 1 ≤ i.val ∧ a.val = i.val+1) ∨
    (b.g ≠ b.s ∧
       ((i.val = 1 ∧ a.val = 0) ∨
        (2 ≤ i.val ∧ a.val = i.val) ∨
        (b.s ≤ i.val ∧ a.val + b.s = i.val + 1) ∨
        (2*b.s ≤ i.val + 1 ∧ a.val = 0))) := by
  have nope (j : b.Index) : b.comb.colors j ≠ {a} :=
    fun eq => Gene.single_pure eq (b.mixed j)
  have := b.species
  simp only [Gene.port,nope,and_false,exists_false,or_false]
  simp only [comb]
  split
  · simp [z,o,Fin.ext_iff]; omega
  · simp [single,Fin.ext_iff]
    split_ifs <;> omega

theorem repeated (a : b.Label) : 2 ≤ b.comb.d a ↔ a.val < b.g-b.s := by
  change 1 < b.comb.d a ↔ _
  rw [b.comb.site_count, one_lt_card]
  simp only [mem_filter, mem_univ, true_and, b.mixed,b.place, ne_eq,Fin.ext_iff]
  have s := b.species
  have g := b.genes
  constructor
  · rintro ⟨i,x,j,y,h⟩
    by_contra ne
    have unique (k : b.Index) (p : b.comb.port k a) :
        k.val = if a.val ≤ 1 then 0 else if b.g = b.s then a.val-1 else a.val := by
      rw [b.place] at p
      split_ifs <;> omega
    exact h ((unique i ((b.place i a).mpr x)).trans (unique j ((b.place j a).mpr y)).symm)
  · intro h
    by_cases p : a.val = 0
    · exact ⟨⟨0,by omega⟩,by dsimp; omega, ⟨1,by omega⟩,by dsimp; omega, by simp⟩
    · by_cases q : a.val = 1
      · exact ⟨⟨0,by omega⟩,by dsimp; omega, ⟨b.s,by omega⟩,by dsimp; omega, by dsimp; omega⟩
      · exact ⟨⟨a.val,by omega⟩,by dsimp; omega,
          ⟨a.val+b.s-1,by omega⟩,by dsimp; omega, by dsimp; omega⟩

theorem merged : b.comb.merged.card = min b.s (b.g-b.s) := by
  rw [← card_range (min b.s (b.g-b.s))]
  refine card_bij (fun a _ => a.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
  · intro a h
    have := (b.repeated a).mp (mem_filter.mp h).2
    rw [mem_range]
    omega
  · intro i h
    rw [mem_range] at h
    let a : b.Label := ⟨i,by omega⟩
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,(b.repeated a).mpr (by dsimp [a]; omega)⟩,rfl⟩

theorem limbs : trees b.comb.network = b.g - 1 := by
  simp [b.good.count_nodes,b.mixed,Index]

theorem inc : b.comb.incidence = b.g :=
  (Gene.saturated b.mixed b.distinct).trans b.gene_count


end Span

end FoldingGap
