import OneHotPruning.Blocks

namespace OneHotPruning

/-! An explicit four-test pruning operator and its finite topological execution.
The input type records the tautological comparison invariant Q <= R or Q >= R;
it does not record, or assume, survival of a candidate.  The generator may use
every earlier cell, so this interface includes the three-predecessor alignment
recurrence as well as repeated pruning of arbitrary candidate subsets. -/

variable {α : Type*} [DecidableEq α]

/-- No candidate is removed; neither a retained-family hypothesis nor an oracle
for the set of survivors appears in the statement. -/
theorem pruneCovered_identity [Nonempty α]
    (S : Finset (CoveredSignature α)) (K δ v : ℚ)
    (hδ : 0 < δ) (hv : δ < v) : pruneCovered S K δ v = S := by
  classical
  by_cases hS : S.Nonempty
  · unfold pruneCovered
    rw [dif_pos hS]
    dsimp only
    apply Finset.ext
    intro s
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hs
      refine ⟨hs, ?_, ?_, ?_, ?_⟩
      · exact criterionD hδ
          ((minimumCandidate S hS (fun r => dScore K δ r.val)).property.2 s hs)
      · exact criterionE hδ hv
          ((minimumCandidate S hS (fun r => eScore K δ v r.val)).property.2 s hs)
      · exact criterionF hδ hv
          ((minimumCandidate S hS (fun r => fScore K δ v r.val)).property.2 s hs)
      · exact criterionG hδ hv (count_pos_of_covers
          (minimumCandidate S hS (fun r => gScore K δ v r.val)).val.property)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [pruneCovered]

/-- The generation induction: once the actual one-hot scoring identity is used,
all finite executions coincide with the same recurrence without pruning. -/
theorem prunedRun_eq_unprunedRun [Nonempty α]
    (generate : ℕ → List (Finset (CoveredSignature α)) → Finset (CoveredSignature α))
    (base : ℕ → ℚ) (δ v : ℚ) (hδ : 0 < δ) (hv : δ < v) :
    ∀ n, prunedRun generate base δ v n = unprunedRun generate n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [prunedRun, unprunedRun, ih,
        pruneCovered_identity _ _ _ _ hδ hv]

variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

/-- At a fixed grid cell, the actual one-hot SP cost is the score used by the
execution theorem.  The only hypotheses identify which rows have been read. -/
theorem source_cell_score (u v δ : ℚ) (a a₀ : M → ℕ) (b b₀ : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a₀ m = 0) (hb : ∀ n, b n = 0 ↔ b₀ n = 0) :
    crossCost u v δ a b =
      dScore (nodeBase u v δ a₀ b₀) δ (coveredTimeSignature a b).val := by
  change crossCost u v δ a b = dScore (nodeBase u v δ a₀ b₀) δ (timeSignature a b)
  rw [cross_cost_identity, nodeBase_same_cell u v δ a a₀ b b₀ ha hb]

/-- The actual four tests also leave every subset of one-hot timestamp states
unchanged; nested pruning therefore cannot evade the conclusion. -/
theorem timestamp_candidates_unchanged [Nonempty M] [Nonempty N]
    (T : Finset ((M → ℕ) × (N → ℕ))) (K δ v : ℚ)
    (hδ : 0 < δ) (hv : δ < v) :
    pruneCovered (T.image (fun t => coveredTimeSignature t.1 t.2)) K δ v =
      T.image (fun t => coveredTimeSignature t.1 t.2) := by
  classical
  exact pruneCovered_identity _ K δ v hδ hv

/-- This is the actual Figure-1 gap-age update expressed in last-letter times.
Consequently signature quotienting loses no transition information in this
one-hot family; no equal-signature predecessor can block a generated signature. -/
theorem timeSignature_advance (a : M → ℕ) (b : N → ℕ)
    (newA : Option M) (newB : Option N) (clock : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock) :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      advanceSignature (timeSignature a b) newA newB := by
  classical
  apply Signature.ext
  · apply Finset.ext
    intro p
    have hap := ha p.1
    have hbp := hb p.2
    unfold advanceSignature timeSignature
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hA : newA = some p.1 <;> by_cases hB : newB = some p.2 <;>
      simp [advanceTimes, hA, hB] <;> (try rw [Finset.mem_filter]) <;> (try simp) <;> omega
  · apply Finset.ext
    intro p
    have hap := ha p.1
    have hbp := hb p.2
    unfold advanceSignature timeSignature
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hA : newA = some p.1 <;> by_cases hB : newB = some p.2 <;>
      simp [advanceTimes, hA, hB] <;> (try rw [Finset.mem_filter]) <;> (try simp) <;> omega

theorem advanceSignature_covers (s : Signature (M × N)) (hs : covers s)
    (newA : Option M) (newB : Option N) : covers (advanceSignature s newA newB) := by
  classical
  intro p
  have hp := hs p
  by_cases hA : newA = some p.1 <;> by_cases hB : newB = some p.2 <;>
    simp [advanceSignature, hA, hB] <;> exact hp

/-- Equal signature representatives always have equal one-hot successors. -/
theorem timestamp_transition_congruent
    (a a' : M → ℕ) (b b' : N → ℕ)
    (newA : Option M) (newB : Option N) (clock clock' : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock)
    (ha' : ∀ m, a' m ≤ clock') (hb' : ∀ n, b' n ≤ clock')
    (heq : timeSignature a b = timeSignature a' b') :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      timeSignature (advanceTimes a' newA clock') (advanceTimes b' newB clock') := by
  rw [timeSignature_advance a b newA newB clock ha hb,
    timeSignature_advance a' b' newA newB clock' ha' hb', heq]

end OneHotPruning
