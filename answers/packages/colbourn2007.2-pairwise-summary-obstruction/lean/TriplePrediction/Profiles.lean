import TriplePrediction.Defs

namespace TriplePrediction

/-- The finite enumerator omits no ordinary pairwise alignment history. -/
theorem histories_complete {xs ys : List Bool} (h : PairHistory xs ys) :
    h ∈ histories xs ys := by
  induction h with
  | nil => simp [histories]
  | @delete a xs ys h ih =>
    cases ys <;> simp [histories,List.mem_map,ih]
  | @insert b xs ys h ih =>
    cases xs <;> simp [histories,List.mem_map,ih]
  | @pair a b xs ys h ih =>
    simp [histories,List.mem_map,ih]

private theorem nodup_map_injective {α β : Type*} (f : α→β)
    (hf : Function.Injective f) {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun hne he => hne (hf he))

/-- No history is enumerated twice; summary multiplicities count distinct paths. -/
theorem histories_nodup : (xs ys : List Bool) → (histories xs ys).Nodup
  | [], [] => by simp [histories]
  | a::xs, [] => by
      rw [histories]
      exact nodup_map_injective (PairHistory.delete a)
        (by intro u v he; injection he) (histories_nodup xs [])
  | [], b::ys => by
      rw [histories]
      exact nodup_map_injective (PairHistory.insert b)
        (by intro u v he; injection he) (histories_nodup [] ys)
  | a::xs, b::ys => by
      rw [histories]
      have hd := nodup_map_injective (PairHistory.delete a)
        (by intro u v he; injection he) (histories_nodup xs (b::ys))
      have hi := nodup_map_injective (PairHistory.insert b)
        (by intro u v he; injection he) (histories_nodup (a::xs) ys)
      have hp := nodup_map_injective (PairHistory.pair a b)
        (by intro u v he; injection he) (histories_nodup xs ys)
      have hdi : ((histories xs (b::ys)).map (PairHistory.delete a) ++
          (histories (a::xs) ys).map (PairHistory.insert b)).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hd,hi,?_⟩
        intro u hu v hv he
        obtain ⟨u',_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
        cases he
      apply List.nodup_append.mpr
      refine ⟨hdi,hp,?_⟩
      intro u hu v hv he
      obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨u',_,rfl⟩ := List.mem_map.mp hu
        cases he
      · obtain ⟨u',_,rfl⟩ := List.mem_map.mp hu
        cases he
termination_by xs ys => xs.length+ys.length
decreasing_by all_goals (simp_wf <;> omega)

/-- All computed summaries are summaries of genuine pairwise alignments. -/
theorem summaries_sound (xs ys : List Bool) (s : Summary)
    (hs : s ∈ summaries xs ys) : ∃ h : PairHistory xs ys, historySummary h=s := by
  obtain ⟨h,_,he⟩ := List.mem_map.mp hs
  exact ⟨h,he⟩

/-- Conversely every pairwise alignment contributes its summary to the enumeration. -/
theorem summaries_complete {xs ys : List Bool} (h : PairHistory xs ys) :
    historySummary h ∈ summaries xs ys := by
  exact List.mem_map.mpr ⟨h,histories_complete h,rfl⟩

end TriplePrediction
