module

public import FoldingGap.FigDefs
public import FoldingGap.TwoSides

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


theorem good : input.Good := by
  constructor
  · decide
  · rfl
  · decide
  · unfold ExistsUnique
    decide
  · decide
  · unfold Gene.degree
    decide
  · unfold Finset.Nonempty
    decide
  · decide

theorem well : input.well := by
  intro i h
  rcases h with rfl | rfl | rfl
  · exact ⟨_,_,Or.inr ⟨1,by decide,rfl⟩,Or.inr ⟨2,by decide,rfl⟩,by decide⟩
  · exact ⟨_,_,Or.inl ⟨1,by decide,rfl⟩,Or.inl ⟨2,by decide,rfl⟩,by decide⟩
  · exact ⟨_,_,Or.inr ⟨4,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,by decide⟩

theorem good_host : Valid host := by
  constructor
  · decide
  · decide
  · unfold Arc; decide
  · unfold Arc; decide
  · rfl
  · rfl
  · rfl
  · decide
  · unfold Function.Injective
    decide
  · decide
  · decide
  · decide

theorem terminal_host : Terminal host := by
  unfold Terminal
  decide

theorem range : ∀ i, input.Mixed i ↔ i.val < 4 := by
  unfold Gene.Mixed
  decide

theorem sites : ∀ a, input.d a = (![1,2,1,2,1] : Tax → ℕ) a := by
  intro a
  have d : ∀ i, (input.Mixed i ∧ input.port i a) ↔ i.val < 4 ∧
      (a ∈ input.buds i ∨ ∃ j ∈ input.branch i, input.colors j = {a}) :=
    fun i => and_congr (range i) Iff.rfl
  rw [Gene.site_count,filter_congr (fun i _ => d i)]
  clear d
  revert a
  decide

theorem shape : hybrids input.network = 2 ∧ excess input.network = 2 ∧
    trees input.network = 4 := by
  have h := good.count_hybrids
  have r := good.count_excess
  have t := good.count_nodes
  rw [Gene.merged,filter_congr (fun a _ => by rw [sites a])] at h
  rw [Gene.incidence,sum_congr rfl (fun a _ => sites a)] at r
  rw [filter_congr (fun i _ => range i)] at t
  have e₁ : (univ.filter (fun i : Id => i.val < 4)).card = 4 := by decide
  have e₂ : (univ.filter (fun a : Tax => 2 ≤ (![1,2,1,2,1] : Tax → ℕ) a)).card = 2 := by decide
  norm_num [Tax,Fin.sum_univ_succ] at r
  omega


end Figure

end FoldingGap
