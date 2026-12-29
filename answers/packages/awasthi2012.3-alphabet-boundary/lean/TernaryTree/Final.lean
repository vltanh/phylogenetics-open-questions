module
public import TernaryTree.Budget
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem choices (t f bad : Family) (g : Stable t f bad) : Plan t f bad := by
  intro s sf nb nt ng
  rcases g s sf with exc|truth|⟨b,ds,display,other⟩|⟨r,opt,stuck⟩
  · exact False.elim (nb exc)
  · exact False.elim (nt truth)
  · rcases display with ⟨st,_⟩|⟨ut,st|bt⟩
    · exact False.elim (nt st)
    · exact False.elim (nt st)
    apply False.elim
    apply ng
    refine ⟨s ∪ b,ut,b,bt,subset_union_right,?_,other.symm⟩
    simp only [Finset.ext_iff,mem_union,mem_sdiff,mem_inter,notMem_empty] at ds ⊢
    grind
  refine ⟨r,?_,stuck⟩
  intro a ar
  obtain ⟨b,ds,eq,dt,df⟩ := opt a ar
  have u : a ∪ b ∉ t := eq ▸ nt
  have ht : a ∈ t ∧ b ∈ t := dt.resolve_right (fun h => u h.1)
  exact ⟨b,ht.1,ht.2,ds,eq,df.elim (fun z => Or.inl z.1) (fun z => z.2)⟩

theorem blocks {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) :
    ∑ e, Hamming (x e) (y e) =
      ∑ i, ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j)) := by
  unfold Hamming
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]

theorem amplify_lower {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) (opt : ℕ)
    (span : ∀ i, opt ≤ ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j))) :
    Fintype.card I * opt ≤ ∑ e, Hamming (x e) (y e) := by
  rw [blocks]
  exact projection opt _ _ span rfl

theorem diagonal {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → J → A) :
    (∑ e, Hamming (fun z : I × J => x e z.2) (fun z => y e z.2)) =
      Fintype.card I * ∑ e, Hamming (x e) (y e) := by
  rw [blocks (fun e (z : I × J) => x e z.2) (fun e z => y e z.2)]
  simp

end TernaryTree
