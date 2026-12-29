module
public import DecodingAttribution.Defs

@[expose] public noncomputable section

namespace DecodingAttribution

private lemma trace_length (P : Alignment 4) (s : Counts 4) (i : Fin 4) :
    P.foldl addColumn s i = s i + (rowTrace i P).length := by
  induction P generalizing s with
  | nil => simp [rowTrace]
  | cons C T ih =>
    rw [List.foldl_cons, ih]
    simp [rowTrace, addColumn, Nat.add_assoc]

private lemma steps_append (P T : Alignment 4) (s : Counts 4) :
    transitions s (P ++ T) = transitions s P ++ transitions (P.foldl addColumn s) T := by
  induction P generalizing s with
  | nil => simp [transitions]
  | cons C T ih => simp [transitions, ih]

private lemma closed_paths (draws paths : List (Alignment 4))
    (start : ∃ D ∈ paths, [] ∈ D.inits)
    (step : ∀ D ∈ paths, ∀ P ∈ D.inits,
      ∀ A ∈ draws, ∀ e ∈ transitions (fun _ => 0) A,
        e.1 = P.foldl addColumn (fun _ => 0) → ∃ R ∈ paths, P ++ [e.2.2] ∈ R.inits)
    (finish : ∀ D ∈ paths, ∀ P ∈ D.inits,
      P.foldl addColumn (fun _ => 0) = toyLengths → P ∈ paths)
    (A : Alignment 4) (h : Feasible toyLengths draws A) : A ∈ paths := by
  obtain ⟨valid, hA⟩ := h
  have hp : ∃ D ∈ paths, A ∈ D.inits := by
    clear valid
    induction A using List.reverseRecOn with
    | nil => exact start
    | append_singleton P c ih =>
      rw [steps_append] at hA
      obtain ⟨D,hD,hi⟩ := ih (fun e he => hA e (List.mem_append.mpr (.inl he)))
      obtain ⟨R,hR,he⟩ := hA _ (List.mem_append.mpr (.inr (by
        rw [transitions]
        exact List.mem_cons_self)))
      exact step D hD P hi R hR _ he rfl
  obtain ⟨D,hD,hi⟩ := hp
  apply finish D hD A hi
  funext i
  simp [trace_length, valid.2 i]

private lemma all_valid :
    ∀ A ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws, Valid toyLengths A := by
  have good : ∀ A ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws,
      ∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q := by decide +kernel
  intro A ha
  refine ⟨good A ha, ?_⟩
  simp only [toyDraws, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> intro i <;> fin_cases i <;>
    simp [rowTrace, toyLengths, toyDecode, anchor, x₁, x₂, y₁, y₂, Finset.filter_insert, Finset.filter_singleton,
      List.range_succ]

theorem toyPaths (A : Alignment 4) :
    Feasible toyLengths toyDraws A ↔
      A ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws := by
  constructor
  · exact closed_paths toyDraws _ (by decide +kernel) (by decide +kernel) (by decide +kernel) A
  intro h
  have steps : ∀ D ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws,
      ∀ e ∈ transitions (fun _ => 0) D,
        ∃ R ∈ toyDraws, e ∈ transitions (fun _ => 0) R := by decide +kernel
  exact ⟨all_valid A h, steps A h⟩

/-- Theorem 1. The synthetic posterior is supported on valid, equal-length alignments. -/
theorem toyPosterior :
    ∀ A ∈ toyDraws, Valid toyLengths A ∧ A.length = 4 ∧ (pairs A).card = 7 := by
  have size : ∀ A ∈ toyDraws, A.length = 4 ∧ (pairs A).card = 7 := by decide +kernel
  intro A h
  exact ⟨all_valid A (by simp [h]), size A h⟩

theorem toyScoreGap :
    weightedScore toyDraws toyDecode = 24 ∧
    (∀ D ∈ toyDraws, weightedScore toyDraws D = 22) ∧
    weightedScore toyDraws [anchor,x₁ ∪ y₁,x₂ ∪ y₂] = 20 ∧
    ∀ B : Alignment 4, Feasible toyLengths toyDraws B → B ≠ toyDecode →
      weightedScore toyDraws B ≤ 22 := by
  have rest : ∀ B ∈ toyDecode :: [anchor,x₁ ∪ y₁,x₂ ∪ y₂] :: toyDraws,
      B ≠ toyDecode → weightedScore toyDraws B ≤ 22 := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun B h => rest B ((toyPaths B).mp h)⟩

theorem toyUnique (A : Alignment 4) :
    Maximizes toyLengths toyDraws A ↔ A = toyDecode := by
  have hd := (toyPaths toyDecode).mpr List.mem_cons_self
  obtain ⟨top, _, _, gap⟩ := toyScoreGap
  constructor
  · intro h
    by_contra he
    have best := h.2 toyDecode hd
    have lower := gap A h.1 he
    omega
  rintro rfl
  refine ⟨hd, ?_⟩
  intro B h
  by_cases hB : B = toyDecode
  · exact le_of_eq (congrArg (weightedScore toyDraws) hB)
  rw [top]
  exact le_trans (gap B h hB) (by decide)

/-- Theorem 1. Strict preference for the singleton tail under the historical objective. -/
theorem toyMaximizer :
    Maximizes toyLengths toyDraws toyDecode ∧
    ∀ B : Alignment 4, Maximizes toyLengths toyDraws B →
      B.length = 5 ∧ pairs B = pairs [anchor] ∧
      ∀ R ∈ toyDraws, expansion B R = 5/4 ∧ precision B R = 1 ∧ «recall» B R = 6/7 := by
  refine ⟨(toyUnique toyDecode).mpr rfl, ?_⟩
  intro B hB
  rw [(toyUnique B).mp hB]
  decide +kernel

theorem toyDrawMetrics :
    ∀ R ∈ toyDraws,
      mean (toyDraws.map fun D => expansion D R) = 1 ∧
      mean (toyDraws.map fun D => precision D R) = 25/28 ∧
      mean (toyDraws.map fun D => «recall» D R) = 25/28 ∧
      mean (toyDraws.map fun D => «recall» D R) - «recall» toyDecode R = 1/28 ∧
      expansion toyDecode R - mean (toyDraws.map fun D => expansion D R) = 1/4 := by
  decide +kernel

theorem toyDegenerate (R : Alignment 4) (hR : R ∈ toyDraws) (A : Alignment 4) :
    Feasible toyLengths [R,R,R,R] A ↔ A = R := by
  have steps : ∀ R ∈ toyDraws, ∀ D ∈ [R], ∀ P ∈ D.inits,
      ∀ A ∈ [R,R,R,R], ∀ e ∈ transitions (fun _ => 0) A,
        e.1 = P.foldl addColumn (fun _ => 0) → ∃ T ∈ [R], P ++ [e.2.2] ∈ T.inits := by
    decide +kernel
  have finish : ∀ R ∈ toyDraws, ∀ D ∈ [R], ∀ P ∈ D.inits,
      P.foldl addColumn (fun _ => 0) = toyLengths → P ∈ [R] := by decide +kernel
  constructor
  · intro h
    have start : ∃ D ∈ [R], [] ∈ D.inits := ⟨R,by simp, by simp [List.mem_inits]⟩
    exact List.mem_singleton.mp
      (closed_paths [R,R,R,R] [R] start (steps R hR) (finish R hR) A h)
  rintro rfl
  exact ⟨(toyPosterior _ hR).1, fun _ h => ⟨_,List.mem_cons_self,h⟩⟩

end DecodingAttribution
