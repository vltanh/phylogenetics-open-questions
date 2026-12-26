module
public import AnchorCut.GadgetScores
@[expose] public section
noncomputable section
namespace AnchorCut

lemma unit_metric : metricCost unitD := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    unfold unitD
    split_ifs <;> norm_num
  · intro x y
    simp [unitD,eq_comm]
  · intro x
    simp [unitD]
  · intro x y z
    unfold unitD
    split_ifs <;> simp_all

lemma zero_metric : metricCost (fun _ _ : Option (Fin 3) => (0 : ℝ)) := by
  simp [metricCost]

def hardAnchorPrice (G : Graph n) (T : Fin 3 → Fin n) : HardRow G T → Price (Fin 3)
  | .inl _ => fun _ _ => 0
  | .inr (.inl _) => fun _ _ => 0
  | .inr (.inr _) => unitD

def hardEdges (G : Graph n) (T : Fin 3 → Fin n) : List (Edge (HardRow G T) (Fin 3)) :=
  (List.ofFn fun j : Fin G.length => ⟨.inl (G.get j).1,.inr (.inl j),unitD⟩) ++
  (List.ofFn fun j : Fin G.length => ⟨.inl (G.get j).2,.inr (.inl j),unitD⟩) ++
  ((Finset.univ : Finset (Copies G T)).toList.map fun a => ⟨.inl (T a.1),.inr (.inr a),unitD⟩)

lemma hardAnchorPrice_metric (G : Graph n) (T : Fin 3 → Fin n) (i : HardRow G T) :
    metricCost (hardAnchorPrice G T i) := by
  rcases i with v | (j | a)
  · exact zero_metric
  · exact zero_metric
  · exact unit_metric

lemma hardEdges_metric (G : Graph n) (T : Fin 3 → Fin n) :
    ∀ e ∈ hardEdges G T, metricCost e.d := by
  intro e he
  simp only [hardEdges,List.mem_append,List.mem_ofFn,List.mem_map] at he
  rcases he with h | h
  · rcases h with h | h
    · obtain ⟨j,rfl⟩ := h
      exact unit_metric
    · obtain ⟨j,rfl⟩ := h
      exact unit_metric
  · obtain ⟨a,_,rfl⟩ := h
    exact unit_metric

lemma hardScore_as_score (G : Graph n) (T : Fin 3 → Fin n)
    (A : Placement (HardRow G T) 3 W) :
    hardScore G T A = score id (hardLetter G T) (hardAnchorPrice G T) (hardEdges G T) A := by
  classical
  unfold score hardEdges hardScore
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type]
  simp only [hardAnchorPrice,anchorRaw,Finset.sum_const_zero,zero_add]
  simp only [List.map_append,List.sum_append,List.map_ofFn,List.map_map,List.sum_ofFn,
    Finset.sum_map_toList]
  simp only [Function.comp_apply,Finset.sum_add_distrib]
  ring

end AnchorCut
