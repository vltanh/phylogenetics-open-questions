module

public import FoldingGap.Bound
public import FoldingGap.Map

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V I S : Type} [Fintype V] [Fintype I] [Fintype S] {N : Graph V S} {T : Gene I S}

theorem preimage_lower (ok : Valid N) (g : T.Good) (m : Matches T.network N) :
    Fintype.card S + excess N ≤ T.genes := by
  rw [← m.excess_eq g.valid ok,add_comm,g.count_excess]
  exact g.bound_incidence

theorem Valid.exact_open (ok : Valid N) (term : Terminal N) :
    ok.openTree.genes = Fintype.card S + excess N := by
  rw [← (ok.open_matches term).excess_eq (ok.open_good term).valid ok,
      add_comm,(ok.open_good term).count_excess]
  exact (Gene.saturated (T := ok.openTree) (ok.color_live term)
    (fun i => Finset.nodup_toList _)).symm

theorem reconstruction (ok : Valid N) :
    (outputs N ↔ Terminal N) ∧ (Terminal N →
      ok.openTree.Good ∧ ok.openTree.well ∧ Matches ok.openTree.network N ∧
      ok.openTree.genes = Fintype.card S + excess N ∧ Reconciles ok.openTree N) := by
  refine ⟨ok.output_iff,fun term => ⟨ok.open_good term,fun _ x => x.elim,ok.open_matches term,
    ok.exact_open term,?_⟩⟩
  let f : Placement (Trunk N) V := ⟨fun _ => N.root,fun _ => N.top⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i
    rw [ite_eq_right (show ¬ok.openTree.spec i from id)]
    exact ok.root_to.mpr rfl
  · intro _ x; exact x.elim
  · exact fun _ _ _ => Or.inl ⟨id,id,rfl,rfl⟩
  · exact fun _ a _ => ⟨ok.from_top (ok.root_not_leaf a).symm,fun x => x.elim⟩

theorem direct_solution (g : T.Good) (w : T.well) :
    Valid T.network ∧ Terminal T.network ∧ Reconciles T T.network ∧
      hybrids T.network = T.merged.card ∧
      excess T.network + Fintype.card S = T.incidence ∧
      trees T.network = (univ.filter T.Mixed).card ∧
      costs T.network ≤ ceilingCost (Fintype.card S) T.genes :=
  ⟨g.valid,g.terminal,g.reconciles w,g.count_hybrids,g.count_excess,g.count_nodes,g.bounds⟩

end FoldingGap
