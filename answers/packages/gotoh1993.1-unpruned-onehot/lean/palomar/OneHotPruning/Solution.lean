import OneHotPruning.Main

/-! Same theorem statements as Challenge; no import of admitted challenges. -/

namespace OneHotPruningChallenge
open OneHotPruning
variable {α : Type*} [DecidableEq α]
variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

theorem pair_identity (u v δ : ℚ) (a b : ℕ) :
    pairCost u v δ a b = pairBase u v δ a b -
      δ * ((if b ≤ a then 1 else 0) + (if a ≤ b then 1 else 0)) := by
  exact OneHotPruning.pair_identity u v δ a b

theorem cross_cost_identity (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) :
    crossCost u v δ a b = dScore (nodeBase u v δ a b) δ (timeSignature a b) := by
  exact OneHotPruning.cross_cost_identity u v δ a b

theorem nodeBase_same_cell (u v δ : ℚ) (a a' : M → ℕ) (b b' : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a' m = 0) (hb : ∀ n, b n = 0 ↔ b' n = 0) :
    nodeBase u v δ a b = nodeBase u v δ a' b' := by
  exact OneHotPruning.nodeBase_same_cell u v δ a a' b b' ha hb

theorem suite_identity [Nonempty α] (S : Finset (Signature α))
    (K δ v : ℚ) (rd re rf rg : Signature α)
    (hδ : 0 < δ) (hv : δ < v)
    (hd : ∀ s ∈ S, dScore K δ rd ≤ dScore K δ s)
    (he : ∀ s ∈ S, eScore K δ v re ≤ eScore K δ v s)
    (hf : ∀ s ∈ S, fScore K δ v rf ≤ fScore K δ v s)
    (hg : covers rg) : suite S K δ v rd re rf rg = S := by
  exact OneHotPruning.suite_identity S K δ v rd re rf rg hδ hv hd he hf hg

theorem losses_union {r s : Signature α} (hs : covers s) :
    losses r s = (((r.lo \ s.lo) ∪ (r.hi \ s.hi)).card : ℚ) := by
  exact OneHotPruning.losses_union hs

theorem dominance_only_self {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hdom : dominates K δ v r s) : s = r := by
  exact OneHotPruning.dominance_only_self hδ hv hdom

theorem trace_timesA {k : ℕ} (x : Fin k → Fin 3) :
    timesA (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampA x (b, j)))).flatten := by
  exact OneHotPruning.trace_timesA x

theorem trace_timesB {k : ℕ} (x : Fin k → Fin 3) :
    timesB (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampB x (b, j)))).flatten := by
  exact OneHotPruning.trace_timesB x

theorem reachable_three_power (k : ℕ) :
    ∃ F : Finset (Signature ((Fin k × Fin 3) × (Fin k × Fin 3))),
      F.card = 3 ^ k ∧ ∀ s ∈ F, ∃ p, Realizes s p := by
  exact OneHotPruning.reachable_three_power k

theorem prunedRun_eq_unprunedRun [Nonempty α]
    (generate : ℕ → List (Finset (CoveredSignature α)) → Finset (CoveredSignature α))
    (base : ℕ → ℚ) (δ v : ℚ) (hδ : 0 < δ) (hv : δ < v) :
    ∀ n, prunedRun generate base δ v n = unprunedRun generate n := by
  exact OneHotPruning.prunedRun_eq_unprunedRun generate base δ v hδ hv

theorem source_cell_score (u v δ : ℚ) (a a₀ : M → ℕ) (b b₀ : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a₀ m = 0) (hb : ∀ n, b n = 0 ↔ b₀ n = 0) :
    crossCost u v δ a b =
      dScore (nodeBase u v δ a₀ b₀) δ (coveredTimeSignature a b).val := by
  exact OneHotPruning.source_cell_score u v δ a a₀ b b₀ ha hb

theorem timeSignature_advance (a : M → ℕ) (b : N → ℕ)
    (newA : Option M) (newB : Option N) (clock : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock) :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      advanceSignature (timeSignature a b) newA newB := by
  exact OneHotPruning.timeSignature_advance a b newA newB clock ha hb

theorem timestamp_transition_congruent
    (a a' : M → ℕ) (b b' : N → ℕ)
    (newA : Option M) (newB : Option N) (clock clock' : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock)
    (ha' : ∀ m, a' m ≤ clock') (hb' : ∀ n, b' n ≤ clock')
    (heq : timeSignature a b = timeSignature a' b') :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      timeSignature (advanceTimes a' newA clock') (advanceTimes b' newB clock') := by
  exact OneHotPruning.timestamp_transition_congruent a a' b b' newA newB clock clock' ha hb ha' hb' heq

theorem timestamp_last_direction (a : M → ℕ) (b : N → ℕ)
    (m : M) (n : N) (d : Move) (clock : ℕ)
    (ha : ∀ i, a i ≤ clock) (hb : ∀ j, b j ≤ clock) :
    decodedMove
      (timeSignature (advanceTimes a (newRowA d m) clock)
        (advanceTimes b (newRowB d n) clock)) m n = d := by
  exact OneHotPruning.timestamp_last_direction a b m n d clock ha hb

theorem generated_allowed_successors (s r : Signature (M × N))
    (m : M) (n : N) (d e next : Move)
    (heq : advanceSignature s (newRowA d m) (newRowB d n) =
      advanceSignature r (newRowA e m) (newRowB e n)) :
    allowed [d, next] ↔ allowed [e, next] := by
  exact OneHotPruning.generated_allowed_successors s r m n d e next heq

theorem terminal_exponential_general (k : ℕ) (hk : 0 < k) (K δ v : ℚ)
    (hδ : 0 < δ) (hv : δ < v) :
    pruneCovered (terminalCandidates k) K δ v = terminalCandidates k ∧
    3 ^ k ≤ (pruneCovered (terminalCandidates k) K δ v).card := by
  exact OneHotPruning.terminal_exponential_general k hk K δ v hδ hv

theorem terminal_exponential (k : ℕ) (hk : 0 < k) :
    pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2 =
      terminalCandidates k ∧
    3 ^ k ≤
      (pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2).card ∧
    ∀ s ∈ terminalCandidates k, ∃ p, Realizes s.val p := by
  exact OneHotPruning.terminal_exponential k hk

end OneHotPruningChallenge
