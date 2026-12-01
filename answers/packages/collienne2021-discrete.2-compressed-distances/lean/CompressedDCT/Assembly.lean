import CompressedDCT.SourceBridge

namespace CompressedDCT

/-- Exact endpoint of repeated unit decrements on a specified raw-tree vertex. -/
theorem down_steps_closed (i d : ℕ) (u : Profile) :
    downSteps i d u = Function.update u i (u i - d) := by
  induction d with
  | zero =>
      funext j
      by_cases e : j = i
      · subst j; simp [downSteps]
      · simp [downSteps, Function.update, e]
  | succ d ih =>
      rw [downSteps, downOne, ih]
      funext j
      by_cases e : j = i
      · subst j
        simp only [Function.update_self]
        omega
      · simp [Function.update, e]

/-- The source cost of an arbitrary valid gap start equals the closed formula. -/
theorem general_gap_cost {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    sweepCharge N k s u =
      ∑ j ∈ Finset.range N, (raised (k + s) u j - u j) := by
  have hs := sweep_mass N k s u
  have heq : mass N (sweep k s u) = mass N (raised (k + s) u) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro j hj
    exact sweep_on_domain lower j (Finset.mem_range.mp hj)
  rw [heq] at hs
  have hd := raised_cost N (k + s) u
  omega

/-- One compilation step preserves the complete raw state and exact source cost. -/
theorem compile_event {α : Type*} (N : ℕ) (e : Event α) (st : State α)
    (ready : GoodEvent N e st) :
    sourceApply N e st = compiledApply N e st ∧
      sourceCost N e st = compiledCost N e st := by
  rcases st with ⟨u, t⟩
  cases e with
  | gap p k s =>
      constructor
      · apply Prod.ext
        · funext j
          by_cases hj : p ≤ j ∧ j < N
          · have hlocal := sweep_on_domain (N := N - p)
              (u := tailProfile p u) (s := s) ready.2 (j - p) (by omega)
            simpa only [sourceApply, compiledApply, offsetRaised, splice,
              if_pos hj] using hlocal
          · simp [sourceApply, compiledApply, offsetRaised, splice, hj]
        · rfl
      · exact general_gap_cost ready.2
  | lower i r =>
      constructor
      · simp only [sourceApply, compiledApply, down_steps_closed]
        congr 2
        have h : r ≤ u i := ready
        omega
      · rfl
  | topology f => exact ⟨rfl, rfl⟩

/-- Combined phase/event assembly: the compiled algorithm has exactly the
source final raw tree, every final timestamp, and the same accumulated length.
Only elementary source preconditions occur; output equality is not assumed. -/
theorem compiled_script_exact {α : Type*} {N : ℕ}
    {es : List (Event α)} {st : State α} (ready : SourceReady N es st) :
    runCompiled N es st = runSource N es st := by
  induction ready with
  | nil st => rfl
  | @cons e es st he hr ih =>
      have h := compile_event N e st he
      simp only [runCompiled, runSource]
      rw [← h.1, ih, ← h.2]

/-- The published source shortestness conclusion transfers to the compiled
complete script. The sole distance premise is exactly the cited source theorem. -/
theorem compiled_distance_transfer {α : Type*} {N d : ℕ}
    {es : List (Event α)} {st goal : State α}
    (ready : SourceReady N es st)
    (source_theorem : runSource N es st = (goal, d)) :
    runCompiled N es st = (goal, d) := by
  rw [compiled_script_exact ready, source_theorem]

end CompressedDCT
