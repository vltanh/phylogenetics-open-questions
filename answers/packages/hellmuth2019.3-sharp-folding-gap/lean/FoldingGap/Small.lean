module

public import FoldingGap.Obstruction

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Span

variable (b : Span)

theorem pos_bound (i : b.Position) :
    i = b.q ∨ (b.pos = true ∧ i = b.top ∧ i.val = 1) := by
  have h : i.val < if b.pos then 2 else 1 := i.isLt
  simp only [top,q,Fin.ext_iff]
  by_cases e : b.pos = true
  · conv at h => rhs; rw [ite_eq_left e]
    by_cases h0 : i.val = 0
    · exact Or.inl h0
    · refine Or.inr ⟨e,?_,by omega⟩
      simp only [ite_eq_left e]
      omega
  · conv at h => rhs; rw [ite_eq_right e]
    exact Or.inl (by omega)

theorem tiny_good : b.tiny.Good := by
  have s : 2 ≤ Fintype.card b.Label := by simpa [Label] using b.species
  constructor
  · exact s
  · rfl
  · intro i
    rcases b.pos_bound i with rfl|⟨p,rfl,_⟩
    · simp [tiny,q]
    · simp [tiny,top,p,q]
  · intro j ne
    rcases b.pos_bound j with rfl|⟨_,e,_⟩
    · have p : b.pos = true := by
        by_contra h
        exact ne (by simp [tiny,top,q,h])
      refine ⟨b.top,by simp [tiny,top,p],?_⟩
      intro i e
      rcases b.pos_bound i with rfl|⟨_,eq,_⟩
      · simp [tiny,q] at e
      · exact eq
    · exact (ne e).elim
  · intro i j h
    rcases b.pos_bound i with rfl|⟨p,rfl,_⟩
    · simp [tiny,q] at h
    · have eq : j = b.q := by simpa [tiny,top,p] using h
      simp [tiny,eq,top,p,q]
  · intro i
    rcases b.pos_bound i with rfl|⟨p,rfl,_⟩
    · simpa [Gene.degree,tiny,q] using s
    · simp [Gene.degree,tiny,top,p]
  · exact fun _ => ⟨b.z,mem_univ _⟩
  · intro i a
    rcases b.pos_bound i with rfl|⟨p,rfl,_⟩
    · simp [tiny,q]
    · simp [tiny,top,p]

theorem tiny_mixed (i : b.Position) : b.tiny.Mixed i := by
  simpa [Gene.Mixed,tiny,Label] using b.species

theorem tiny_distinct (i : b.Position) : (b.tiny.buds i).Nodup := by
  simp only [tiny]; split
  · exact nodup_toList _
  · simp

theorem positions :
    (univ : Finset b.Position) = if b.pos then {b.q,b.top} else {b.q} := by
  ext i
  rcases b.pos_bound i with rfl|⟨p,rfl,_⟩
  · split <;> simp
  · simp [p]

theorem tiny_genes : b.tiny.genes = b.s + (if b.pos then 1 else 0) := by
  rw [Gene.genes,b.positions]
  split
  · rename_i p
    have ne : b.q ≠ b.top := by simp [q,top,p]
    rw [sum_insert (by simpa using ne),sum_singleton]
    simp [tiny,q,top,p,Label]
  · simp [tiny,q,Label]

theorem no_excess {V S : Type} [Fintype V] (N : Graph V S) (h : hybrids N = 0) :
    excess N = 0 := by
  apply sum_eq_zero
  intro v _
  have ne : ¬ Hybrid N v := fun q => by
    have := (Valid.exists_hybrid N).mpr ⟨v,q⟩
    omega
  unfold Hybrid at ne
  omega

theorem tiny_costs : costs b.tiny.network = floorCost b.s b.pos := by
  have ht := Valid.mass b.tiny.network
  have zero := no_excess b.tiny.network
  have t := b.tiny_good.count_nodes
  simp [b.tiny_mixed,Position] at t
  have r := b.tiny_good.count_excess
  rw [Gene.saturated b.tiny_mixed b.tiny_distinct,b.tiny_genes] at r
  have v := b.tiny_good.valid.total_vertices
  have e := b.tiny_good.valid.total_arcs
  have l := Valid.upper_level b.tiny.network
  have p := Valid.has_block b.tiny.network
  simp only [Label,Fintype.card_fin] at r v
  unfold costs floorCost
  by_cases h : b.pos = true <;> simp [h] at ht t r ⊢ <;> omega


end Span

end FoldingGap
