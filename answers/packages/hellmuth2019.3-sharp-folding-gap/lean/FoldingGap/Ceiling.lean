module

public import FoldingGap.Detour

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

theorem common_level {V S : Type} [Fintype V] {N : Graph V S}
    (same : ∀ u v, Hybrid N u → Hybrid N v → together N u v) :
    level N = hybrids N := by
  apply le_antisymm (Valid.upper_level N)
  have block : commonBlock N (univ.filter (Hybrid N)) :=
    ⟨fun _ h => (mem_filter.mp h).2,
     fun u e v f => same u v (mem_filter.mp e).2 (mem_filter.mp f).2⟩
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,block⟩)

namespace Span
variable (b : Span)

theorem survives (u z : b.comb.Code) (h : Hybrid b.comb.network u) :
    ∃ i, Arc b.comb.network (b.bar i) u ∧ b.bar i ≠ z := by
  obtain ⟨a,rfl⟩ := (b.good.hybrid_iff _).mp h
  have eq : b.comb.gate a = .joint a := by rw [Gene.gate,dite_eq_left a.property]
  obtain ⟨p,q,hp,hq,d⟩ := b.good.valid.two_parents h
  have site (p : b.comb.Code) (e : Arc b.comb.network p (.joint a)) : ∃ i, b.bar i = p := by
    rw [← eq,← b.comb.parent,b.comb.end_entry b.good] at e
    obtain ⟨i,rfl,_⟩ := e
    exact ⟨i.val,rfl⟩
  obtain ⟨i,rfl⟩ := site p hp
  obtain ⟨j,rfl⟩ := site q hq
  by_cases e : b.bar i = z
  · exact ⟨j,hq,fun f => d (e.trans f.symm)⟩
  · exact ⟨i,hp,e⟩

theorem full_block : level b.comb.network = hybrids b.comb.network := by
  by_cases many : 2 ≤ b.g-b.s
  · apply common_level
    intro u v hu hv z left right
    obtain ⟨i,e,li⟩ := b.survives u z hu
    obtain ⟨j,f,rj⟩ := b.survives v z hv
    have p : avoiding b.comb.network z (b.bar i) (b.bar j) := by
      rcases le_total i.val j.val with ij | ji
      · exact b.around many _ _ _ ij li rj
      · exact b.reverse (b.around many _ _ _ ji rj li)
    exact (p.head ⟨left,li,Or.inr e⟩).tail ⟨rj,right,Or.inl f⟩
  · have h := b.good.count_hybrids.trans b.merged
    have e := Valid.upper_level b.comb.network
    have p := Valid.has_block b.comb.network
    omega

theorem ceiling : costs b.comb.network = ceilingCost b.s b.g := by
  have h := b.good.count_hybrids.trans b.merged
  have r := b.good.count_excess.trans b.inc
  have t := b.limbs
  have v := b.good.valid.total_vertices
  have e := b.good.valid.total_arcs
  have l := b.full_block
  have := b.species
  have := b.genes
  simp only [Label,Fintype.card_fin] at r v
  simp only [costs,ceilingCost,Costs.mk.injEq]
  omega

end Span

end FoldingGap
