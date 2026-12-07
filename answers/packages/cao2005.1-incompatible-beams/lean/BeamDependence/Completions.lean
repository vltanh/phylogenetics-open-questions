module
public import BeamDependence.Results

public section

namespace BeamDependence

theorem base_completions :
    (validAlignment baseRows kqCompletion ∧ keeps kqCompletion (kqBeam 0)) ∧
    (validAlignment baseRows lwCompletion ∧ keeps lwCompletion (lwBeam 0)) := by
  have valid (which : Bool) : validAlignment baseRows
      (if which then lwCompletion else kqCompletion) := by
    cases which
    all_goals
      constructor
      · intro i; fin_cases i <;> decide
      · intro c hc
        simp only [Bool.false_eq_true, ↓reduceIte, kqCompletion, lwCompletion, alignmentColumns] at hc
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_range] at hj
        interval_cases j <;> decide
  refine ⟨⟨valid false, 6, ?_⟩, ⟨valid true, 6, ?_⟩⟩
  all_goals
    intro i j hj
    change j < 2 at hj
    fin_cases i <;> interval_cases j <;> exact ⟨by decide, _, rfl, by decide⟩

theorem padded_alignment_valid {A : Alignment 4} (h : validAlignment baseRows A) (n : ℕ) :
    validAlignment (paddedRows n) (paddedCompletion n A) := by
  have pad (i : Fin 4) :
      (List.replicate n paddedColumn).filterMap (fun c => c i) =
        List.replicate n (!['D', 'E', 'F', 'H'] i) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, paddedColumn, ih]
  constructor
  · intro i
    simp only [paddedCompletion, paddedRows, List.filterMap_append, ← List.append_assoc]
    rw [pad i, h.1 i, List.append_assoc]
  · intro c hc
    simp only [paddedCompletion, List.mem_append] at hc
    rcases hc with hc | hA | hc
    · have hc' := List.eq_of_mem_replicate hc
      exact ⟨0, by simp [hc', paddedColumn]⟩
    · exact h.2 c hA
    · have hc' := List.eq_of_mem_replicate hc
      exact ⟨0, by simp [hc', paddedColumn]⟩

theorem padded_column {A : Alignment 4} {row : Fin 4} {r c : ℕ}
    (h : containsAt A row r c) (n : ℕ) :
    containsAt (paddedCompletion n A) row (n + r) (n + c) := by
  obtain ⟨hlen, col, hcol, hpresent⟩ := h
  have hc : c < A.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hcol
    simp at hcol
  have hshift : (List.replicate n paddedColumn).length ≤ n + c := by simp
  have htake :
      (paddedCompletion n A).take (n + c) = List.replicate n paddedColumn ++ A.take c := by
    rw [paddedCompletion, List.take_append, List.take_replicate, min_eq_right (Nat.le_add_right n c)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.take_append, Nat.sub_eq_zero_of_le hc.le, List.take_zero, List.append_nil]
  have hpad : ((List.replicate n paddedColumn).filterMap (fun x => x row)).length = n := by
    clear hshift htake
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, paddedColumn, ih]
  refine ⟨?_, col, ?_, hpresent⟩
  · rw [htake, List.filterMap_append, List.length_append, hlen, hpad]
  · rw [paddedCompletion, List.getElem?_append_right hshift]
    simpa [List.getElem?_append_left hc] using hcol

theorem padded_completions (n : ℕ) :
    (∃ A, validAlignment (paddedRows n) A ∧ keeps A (kqBeam n)) ∧
    (∃ B, validAlignment (paddedRows n) B ∧ keeps B (lwBeam n)) := by
  obtain ⟨⟨hkv, ⟨c, hc⟩⟩, ⟨hlv, ⟨d, hd⟩⟩⟩ := base_completions
  refine ⟨⟨paddedCompletion n kqCompletion, padded_alignment_valid hkv n, n + c, ?_⟩,
          ⟨paddedCompletion n lwCompletion, padded_alignment_valid hlv n, n + d, ?_⟩⟩
  · intro i j hj
    simpa only [kqBeam, Nat.zero_add, Nat.add_assoc] using padded_column (hc i j hj) n
  · intro i j hj
    simpa only [lwBeam, Nat.zero_add, Nat.add_assoc] using padded_column (hd i j hj) n

theorem stage_zero_changes_output (all : Bool) :
    (∃ a A, strongest baseRows sourceScoring (if all then firstPairs else firstPairs.take 1) 5 a ∧
      validAlignment baseRows A ∧ keeps A a) ∧
    (∃ b B, strongest baseRows sourceScoring (if all then secondPairs else secondPairs.take 1) 5 b ∧
      validAlignment baseRows B ∧ keeps B b) ∧
    (∀ a b : Anchor 4, ∀ A B,
      strongest baseRows sourceScoring (if all then firstPairs else firstPairs.take 1) 5 a →
      strongest baseRows sourceScoring (if all then secondPairs else secondPairs.take 1) 5 b →
      keeps A a → keeps B b → A ≠ B) := by
  obtain ⟨⟨hA, ha⟩, ⟨hB, hb⟩⟩ := base_completions
  have hka := (strongest_unpadded false all (kqBeam 0)).mpr rfl
  have hlb := (strongest_unpadded true all (lwBeam 0)).mpr rfl
  refine ⟨⟨kqBeam 0, kqCompletion, hka, hA, ha⟩, ⟨lwBeam 0, lwCompletion, hlb, hB, hb⟩, ?_⟩
  intro a b A B hx hy hxa hyb
  have hx' := (strongest_unpadded false all a).mp hx
  have hy' := (strongest_unpadded true all b).mp hy
  change a = kqBeam 0 at hx'
  change b = lwBeam 0 at hy'
  subst a
  subst b
  exact incompatible_completions 0 hxa hyb

end BeamDependence
