module
public import StarRefinement.Blocks
public import StarRefinement.AlignmentFinite
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem sum_flatMap_aux (L : List β) (f : β → List ℝ) :
    (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum := by
  induction L <;> simp_all

theorem sum_finRange_aux (f : Fin p → ℝ) : ((List.finRange p).map f).sum = ∑ j,f j := by
  simpa [List.finRange,Function.comp_def] using (show (List.ofFn f).sum = ∑ j,f j from List.sum_ofFn)

/-- Manuscript theorem `blocks`, in the original concrete alignment model. -/
theorem cost_interleave (d : Price α) (b : Fin k → Nat) (B : Fin (p+1) → Aln α k)
    (a : Fin p → Col α k) :
    cost d b (interleave B a) = (∑ j, priceColumn d b (a j)) + ∑ j, cost d b (B j) := by
  simp only [interleave,cost,List.map_append,List.sum_append,List.map_flatMap,sum_flatMap_aux,
    List.map_map,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
  rw [Fin.sum_univ_castSucc,sum_finRange_aux]
  simp only [Finset.sum_add_distrib]
  ring

/-- Manuscript theorem `blocks`, in the original concrete alignment model. -/
theorem refinement_value_core (T : Profile α k p) (d : Price α) :
    refineValue T d = (∑ j, priceColumn d (fun _ => 1) (T.anchors j)) +
      ∑ j, optimum d (fun _ => 1) (T.slots j) := by
  choose B legal values minimal using fun j => optimum_attained d (fun _ => 1) (T.slots j)
  have score : cost d (fun _ => 1) (interleave B T.anchors) =
      (∑ j, priceColumn d (fun _ => 1) (T.anchors j)) + ∑ j, optimum d (fun _ => 1) (T.slots j) := by
    rw [cost_interleave]
    simp only [values]
  have least : IsLeast {z | ∃ A, compatible T A ∧ cost d (fun _ => 1) A = z}
      (cost d (fun _ => 1) (interleave B T.anchors)) := by
    refine ⟨⟨interleave B T.anchors,interleave_compatible T B legal,rfl⟩,?_⟩
    rintro z ⟨A,ha,rfl⟩
    obtain ⟨C,lc,eq⟩ := blocks_from_compatible T A ha
    rw [← eq,cost_interleave,cost_interleave]
    gcongr with j
    exact minimal j (C j) (lc j)
  exact least.csInf_eq.trans score

end StarRefinement
