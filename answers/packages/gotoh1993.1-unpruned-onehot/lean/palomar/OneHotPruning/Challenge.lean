import Mathlib

/-! Independent challenge model, copied from canonical definitions. -/

/-!
The exact Boolean tests in Gotoh (1993), equations (8)--(11).
`lo` records Q <= R and `hi` records Q >= R.  The score model is
proved for literal one-marker rows in `OneHot.lean`, not assumed as
an unproved property of the source algorithm.
-/
namespace OneHotPruning

@[ext] structure Signature (α : Type*) where
  lo : Finset α
  hi : Finset α
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

def loCount (s : Signature α) : ℚ := s.lo.card

def hiCount (s : Signature α) : ℚ := s.hi.card

def dScore (K δ : ℚ) (s : Signature α) : ℚ :=
  K - δ * (loCount s + hiCount s)

def eScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * loCount s

def fScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * hiCount s

def gScore (K δ v : ℚ) (s : Signature α) : ℚ :=
  dScore K δ s + v * (loCount s + hiCount s)

/-- Equivalent to the disjunction of strict Boolean inequalities (8A),(8B). -/
def passD (s r : Signature α) : Prop :=
  s = r ∨ ¬ (r.lo ⊆ s.lo ∧ r.hi ⊆ s.hi)

/-- Equivalent to (9B),(9C), with the chosen reference retained. -/
def passE (s r : Signature α) : Prop :=
  s = r ∨ ¬ (s.lo ⊆ r.lo ∧ r.hi ⊆ s.hi)

/-- Equivalent to (10A),(10B), with the chosen reference retained. -/
def passF (s r : Signature α) : Prop :=
  s = r ∨ ¬ (r.lo ⊆ s.lo ∧ s.hi ⊆ r.hi)

def passG (K δ v : ℚ) (s r : Signature α) : Prop :=
  s = r ∨ dScore K δ s < gScore K δ v r

def covers (s : Signature α) : Prop :=
  ∀ x : α, x ∈ s.lo ∨ x ∈ s.hi

/-- The two losses are disjoint for a covered target signature, so this is
exactly the Boolean-union penalty of Kececioglu--Starrett dominance pruning. -/
def losses (r s : Signature α) : ℚ :=
  (r.lo \ s.lo).card + (r.hi \ s.hi).card

def dominates (K δ v : ℚ) (r s : Signature α) : Prop :=
  dScore K δ s ≥ dScore K δ r + v * losses r s

/-- One arbitrary pass of all four source tests, on distinct signatures. -/
noncomputable def suite (S : Finset (Signature α)) (K δ v : ℚ)
    (rd re rf rg : Signature α) : Finset (Signature α) := by
  classical
  exact S.filter (fun s => passD s rd ∧ passE s re ∧ passF s rf ∧ passG K δ v s rg)

/-- Zero is the timestamp of a row whose single letter has not been consumed. -/
def active (t : ℕ) : ℚ := if t = 0 then 0 else 1

def dormant (a b : ℕ) : ℚ := if a = 0 ∧ b = 0 then 1 else 0

/-- Ordinary affine sum-of-pairs cost after removing gap-gap columns.
Each row contains at most one letter.  Unlike an abstract score oracle,
this definition lists all possible pairwise alignments explicitly. -/
def pairCost (u v δ : ℚ) (a b : ℕ) : ℚ :=
  if a = 0 then (if b = 0 then 0 else u + v)
  else if b = 0 then u + v
  else if a = b then 2 * (u + v) - δ
  else 2 * (u + v)

def pairBase (u v δ : ℚ) (a b : ℕ) : ℚ :=
  (u + v) * (active a + active b) + δ * (1 + dormant a b)

noncomputable def timeSignature {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (a : M → ℕ) (b : N → ℕ) : Signature (M × N) := by
  classical
  exact ⟨Finset.univ.filter (fun p => b p.2 ≤ a p.1),
    Finset.univ.filter (fun p => a p.1 ≤ b p.2)⟩

def crossCost {M N : Type*} [Fintype M] [Fintype N]
    (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) : ℚ :=
  ∑ p : M × N, pairCost u v δ (a p.1) (b p.2)

def nodeBase {M N : Type*} [Fintype M] [Fintype N]
    (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) : ℚ :=
  ∑ p : M × N, pairBase u v δ (a p.1) (b p.2)

/-- Three actual allowed alignment blocks, all ending with a diagonal.
0: DDD; 1: HDVD; 2: VDHD.  H consumes a column from A. -/
inductive Move where
  | H | V | D
  deriving DecidableEq, Fintype, Repr

def block (c : Fin 3) : List Move :=
  if c = 0 then [.D, .D, .D]
  else if c = 1 then [.H, .D, .V, .D]
  else [.V, .D, .H, .D]

def localA (c j : Fin 3) : ℕ :=
  if c = 0 then j.val + 1
  else if c = 1 then ![1, 2, 4] j
  else ![2, 3, 4] j

def localB (c j : Fin 3) : ℕ :=
  if c = 0 then j.val + 1
  else if c = 1 then ![2, 3, 4] j
  else ![1, 2, 4] j

def width (c : Fin 3) : ℕ := (block c).length

def offset {k : ℕ} (x : Fin k → Fin 3) (b : Fin k) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < b), width (x i)

def stampA {k : ℕ} (x : Fin k → Fin 3) (p : Fin k × Fin 3) : ℕ :=
  offset x p.1 + localA (x p.1) p.2

def stampB {k : ℕ} (x : Fin k → Fin 3) (p : Fin k × Fin 3) : ℕ :=
  offset x p.1 + localB (x p.1) p.2

noncomputable def blockSignature {k : ℕ} (x : Fin k → Fin 3) :
    Signature ((Fin k × Fin 3) × (Fin k × Fin 3)) :=
  timeSignature (stampA x) (stampB x)

noncomputable def blockFamily (k : ℕ) :
    Finset (Signature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  exact Finset.univ.image (fun x : Fin k → Fin 3 => blockSignature x)

/-- The allowed-path condition is local: adjacent H,V and V,H are forbidden. -/
def allowed (p : List Move) : Prop :=
  p.IsChain (fun a b => ¬ (a = .H ∧ b = .V) ∧ ¬ (a = .V ∧ b = .H))

def trace {k : ℕ} (x : Fin k → Fin 3) : List Move :=
  (List.ofFn x).flatMap block

/-- Literal time parser: every move advances the clock; `skip` consumes no row. -/
def timesFrom (skip : Move) (t : ℕ) : List Move → List ℕ
  | [] => []
  | m :: p => if m = skip then timesFrom skip (t + 1) p
      else (t + 1) :: timesFrom skip (t + 1) p

def timesA (p : List Move) : List ℕ := timesFrom .V 0 p

def timesB (p : List Move) : List ℕ := timesFrom .H 0 p

def consumesA (p : List Move) : ℕ := p.count .H + p.count .D

def consumesB (p : List Move) : ℕ := p.count .V + p.count .D

/-- Source path semantics for rows ordered first by block, then by local index.
The timestamps are read from actual moves, and both profiles' orders are fixed. -/
def Realizes {k : ℕ}
    (s : Signature ((Fin k × Fin 3) × (Fin k × Fin 3))) (p : List Move) : Prop :=
  allowed p ∧ consumesA p = 3 * k ∧ consumesB p = 3 * k ∧
  ∃ a b : (Fin k × Fin 3) → ℕ,
    timesA p = (List.ofFn (fun i => List.ofFn (fun j => a (i, j)))).flatten ∧
    timesB p = (List.ofFn (fun i => List.ofFn (fun j => b (i, j)))).flatten ∧
    timeSignature a b = s

instance signatureFinite {α : Type*} [DecidableEq α] [Finite α] :
    Finite (Signature α) := by
  apply Finite.of_injective (fun s : Signature α => (s.lo, s.hi))
  intro a b h
  exact Signature.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! Candidate sets and the exact pruning recurrence. -/

abbrev CoveredSignature (α : Type*) [DecidableEq α] :=
  {s : Signature α // covers s}

/-- An actual minimum is chosen from the current finite candidate set. -/
noncomputable def minimumCandidate (S : Finset (CoveredSignature α))
    (hS : S.Nonempty) (f : CoveredSignature α → ℚ) :
    {r : CoveredSignature α // r ∈ S ∧ ∀ s ∈ S, f r ≤ f s} := by
  classical
  exact ⟨Classical.choose (S.exists_min_image f hS),
    Classical.choose_spec (S.exists_min_image f hS)⟩

/-- Literal simultaneous D/E/F/G filtering, including empty candidate sets. -/
noncomputable def pruneCovered (S : Finset (CoveredSignature α))
    (K δ v : ℚ) : Finset (CoveredSignature α) := by
  classical
  exact if hS : S.Nonempty then
    let rd := minimumCandidate S hS (fun s => dScore K δ s.val)
    let re := minimumCandidate S hS (fun s => eScore K δ v s.val)
    let rf := minimumCandidate S hS (fun s => fScore K δ v s.val)
    let rg := minimumCandidate S hS (fun s => gScore K δ v s.val)
    S.filter (fun s => passD s.val rd.val.val ∧ passE s.val re.val.val ∧
      passF s.val rf.val.val ∧ passG K δ v s.val rg.val.val)
  else ∅

/-- Cells are processed in any topological order.  The generator receives every
earlier retained cell, not an assumed unpruned candidate list. -/
noncomputable def prunedRun
    (generate : ℕ → List (Finset (CoveredSignature α)) → Finset (CoveredSignature α))
    (base : ℕ → ℚ) (δ v : ℚ) : ℕ → List (Finset (CoveredSignature α))
  | 0 => []
  | n + 1 =>
      let previous := prunedRun generate base δ v n
      previous ++ [pruneCovered (generate n previous) (base n) δ v]

def unprunedRun
    (generate : ℕ → List (Finset (CoveredSignature α)) → Finset (CoveredSignature α)) :
    ℕ → List (Finset (CoveredSignature α))
  | 0 => []
  | n + 1 =>
      let previous := unprunedRun generate n
      previous ++ [generate n previous]

variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

theorem signature_covers (a : M → ℕ) (b : N → ℕ) : covers (timeSignature a b) := by
  intro p
  simp only [timeSignature, Finset.mem_filter, Finset.mem_univ, true_and]
  exact le_total (b p.2) (a p.1)

/-- Every actual gap-age comparison state supplies the input invariant. -/
noncomputable def coveredTimeSignature (a : M → ℕ) (b : N → ℕ) :
    CoveredSignature (M × N) :=
  ⟨timeSignature a b, signature_covers a b⟩

/-- One one-hot column consumes the next row on one or both sides.  Comparisons
in its new row/column are overwritten; all other comparisons remain unchanged. -/
noncomputable def advanceSignature (s : Signature (M × N))
    (newA : Option M) (newB : Option N) : Signature (M × N) := by
  classical
  exact ⟨Finset.univ.filter (fun p =>
      if newA = some p.1 then True else if newB = some p.2 then False else p ∈ s.lo),
    Finset.univ.filter (fun p =>
      if newB = some p.2 then True else if newA = some p.1 then False else p ∈ s.hi)⟩

def advanceTimes {R : Type*} [DecidableEq R]
    (old : R → ℕ) (next : Option R) (clock : ℕ) : R → ℕ :=
  fun r => if next = some r then clock + 1 else old r

/-- At an interior cell, inspect the latest consumed row on each side.
Both weak comparisons mean D; only the first means H; only the second means V.
For arbitrary signatures with neither bit this total function returns V, but
the one-column decoding theorem below never uses such an invalid pair. -/
noncomputable def decodedMove (s : Signature (M × N)) (m : M) (n : N) : Move := by
  classical
  exact if (m, n) ∈ s.lo then
    (if (m, n) ∈ s.hi then .D else .H)
  else .V

/-- The new row of the first profile, if the move consumes one. -/
def newRowA (d : Move) (m : M) : Option M :=
  match d with
  | .H | .D => some m
  | .V => none

/-- The new row of the second profile, if the move consumes one. -/
def newRowB (d : Move) (n : N) : Option N :=
  match d with
  | .H => none
  | .V | .D => some n

/-- The unpruned terminal source semantics: all and only signatures realized by
literal legal paths consuming the two profiles. This definition has no pruning
or retained-state assumption. Transition congruence in Execution justifies the
usual state-merged three-predecessor implementation of this path semantics. -/
noncomputable def terminalCandidates (k : ℕ) :
    Finset (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  letI := Fintype.ofFinite (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3)))
  exact Finset.univ.filter (fun s => ∃ p, Realizes s.val p)

noncomputable def coveredBlockFamily (k : ℕ) :
    Finset (CoveredSignature ((Fin k × Fin 3) × (Fin k × Fin 3))) := by
  classical
  exact Finset.univ.image (fun x : Fin k → Fin 3 =>
    coveredTimeSignature (stampA x) (stampB x))


end OneHotPruning

namespace OneHotPruningChallenge
open OneHotPruning
variable {α : Type*} [DecidableEq α]
variable {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N]

theorem pair_identity (u v δ : ℚ) (a b : ℕ) :
    pairCost u v δ a b = pairBase u v δ a b -
      δ * ((if b ≤ a then 1 else 0) + (if a ≤ b then 1 else 0)) := by
  sorry

theorem cross_cost_identity (u v δ : ℚ) (a : M → ℕ) (b : N → ℕ) :
    crossCost u v δ a b = dScore (nodeBase u v δ a b) δ (timeSignature a b) := by
  sorry

theorem nodeBase_same_cell (u v δ : ℚ) (a a' : M → ℕ) (b b' : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a' m = 0) (hb : ∀ n, b n = 0 ↔ b' n = 0) :
    nodeBase u v δ a b = nodeBase u v δ a' b' := by
  sorry

theorem suite_identity [Nonempty α] (S : Finset (Signature α))
    (K δ v : ℚ) (rd re rf rg : Signature α)
    (hδ : 0 < δ) (hv : δ < v)
    (hd : ∀ s ∈ S, dScore K δ rd ≤ dScore K δ s)
    (he : ∀ s ∈ S, eScore K δ v re ≤ eScore K δ v s)
    (hf : ∀ s ∈ S, fScore K δ v rf ≤ fScore K δ v s)
    (hg : covers rg) : suite S K δ v rd re rf rg = S := by
  sorry

theorem losses_union {r s : Signature α} (hs : covers s) :
    losses r s = (((r.lo \ s.lo) ∪ (r.hi \ s.hi)).card : ℚ) := by
  sorry

theorem dominance_only_self {s r : Signature α} {K δ v : ℚ}
    (hδ : 0 < δ) (hv : δ < v)
    (hdom : dominates K δ v r s) : s = r := by
  sorry

theorem trace_timesA {k : ℕ} (x : Fin k → Fin 3) :
    timesA (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampA x (b, j)))).flatten := by
  sorry

theorem trace_timesB {k : ℕ} (x : Fin k → Fin 3) :
    timesB (trace x) =
      (List.ofFn (fun b => List.ofFn (fun j => stampB x (b, j)))).flatten := by
  sorry

theorem reachable_three_power (k : ℕ) :
    ∃ F : Finset (Signature ((Fin k × Fin 3) × (Fin k × Fin 3))),
      F.card = 3 ^ k ∧ ∀ s ∈ F, ∃ p, Realizes s p := by
  sorry

theorem prunedRun_eq_unprunedRun [Nonempty α]
    (generate : ℕ → List (Finset (CoveredSignature α)) → Finset (CoveredSignature α))
    (base : ℕ → ℚ) (δ v : ℚ) (hδ : 0 < δ) (hv : δ < v) :
    ∀ n, prunedRun generate base δ v n = unprunedRun generate n := by
  sorry

theorem source_cell_score (u v δ : ℚ) (a a₀ : M → ℕ) (b b₀ : N → ℕ)
    (ha : ∀ m, a m = 0 ↔ a₀ m = 0) (hb : ∀ n, b n = 0 ↔ b₀ n = 0) :
    crossCost u v δ a b =
      dScore (nodeBase u v δ a₀ b₀) δ (coveredTimeSignature a b).val := by
  sorry

theorem timeSignature_advance (a : M → ℕ) (b : N → ℕ)
    (newA : Option M) (newB : Option N) (clock : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock) :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      advanceSignature (timeSignature a b) newA newB := by
  sorry

theorem timestamp_transition_congruent
    (a a' : M → ℕ) (b b' : N → ℕ)
    (newA : Option M) (newB : Option N) (clock clock' : ℕ)
    (ha : ∀ m, a m ≤ clock) (hb : ∀ n, b n ≤ clock)
    (ha' : ∀ m, a' m ≤ clock') (hb' : ∀ n, b' n ≤ clock')
    (heq : timeSignature a b = timeSignature a' b') :
    timeSignature (advanceTimes a newA clock) (advanceTimes b newB clock) =
      timeSignature (advanceTimes a' newA clock') (advanceTimes b' newB clock') := by
  sorry

theorem timestamp_last_direction (a : M → ℕ) (b : N → ℕ)
    (m : M) (n : N) (d : Move) (clock : ℕ)
    (ha : ∀ i, a i ≤ clock) (hb : ∀ j, b j ≤ clock) :
    decodedMove
      (timeSignature (advanceTimes a (newRowA d m) clock)
        (advanceTimes b (newRowB d n) clock)) m n = d := by
  sorry

theorem generated_allowed_successors (s r : Signature (M × N))
    (m : M) (n : N) (d e next : Move)
    (heq : advanceSignature s (newRowA d m) (newRowB d n) =
      advanceSignature r (newRowA e m) (newRowB e n)) :
    allowed [d, next] ↔ allowed [e, next] := by
  sorry

theorem terminal_exponential_general (k : ℕ) (hk : 0 < k) (K δ v : ℚ)
    (hδ : 0 < δ) (hv : δ < v) :
    pruneCovered (terminalCandidates k) K δ v = terminalCandidates k ∧
    3 ^ k ≤ (pruneCovered (terminalCandidates k) K δ v).card := by
  sorry

theorem terminal_exponential (k : ℕ) (hk : 0 < k) :
    pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2 =
      terminalCandidates k ∧
    3 ^ k ≤
      (pruneCovered (terminalCandidates k) (7 * ((3 * k) * (3 * k) : ℕ)) 1 2).card ∧
    ∀ s ∈ terminalCandidates k, ∃ p, Realizes s.val p := by
  sorry

end OneHotPruningChallenge
