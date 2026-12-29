import GhostMemory.Main

/-! Exact profile merging. Tokens may carry arbitrary amino-acid/nucleotide
payloads. `shape` gives the explicit ghost/gap/residue interpretation and
`extra` gives any nonnegative column-local substitution or event cost. -/
namespace GhostMemory

inductive Move (α β : Type*) where
  | left : α → Move α β
  | right : β → Move α β
  | both : α → β → Move α β

inductive Merges {α β : Type*} : List α → List β → List (Move α β) → Prop
  | nil : Merges [] [] []
  | left {a : α} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges (a :: as) bs (.left a :: ms)
  | right {b : β} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges as (b :: bs) (.right b :: ms)
  | both {a : α} {b : β} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges (a :: as) (b :: bs) (.both a b :: ms)

def moveCharge {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (m : Move α β) : ℕ := extra m + charge w q (shape m)

def mergeScore {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ) :
    State n → List (Move α β) → ℕ
  | _, [] => 0
  | q, m :: ms => moveCharge w shape extra q m +
      mergeScore w shape extra (step q (shape m)) ms

def bestMerge {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) : ℕ :=
  match as, bs with
  | [], [] => 0
  | a :: as, [] => moveCharge w shape extra q (.left a) +
      bestMerge w shape extra (step q (shape (.left a))) as []
  | [], b :: bs => moveCharge w shape extra q (.right b) +
      bestMerge w shape extra (step q (shape (.right b))) [] bs
  | a :: as, b :: bs =>
      min (moveCharge w shape extra q (.left a) +
        bestMerge w shape extra (step q (shape (.left a))) as (b :: bs))
      (min (moveCharge w shape extra q (.right b) +
        bestMerge w shape extra (step q (shape (.right b))) (a :: as) bs)
        (moveCharge w shape extra q (.both a b) +
        bestMerge w shape extra (step q (shape (.both a b))) as bs))
termination_by as.length + bs.length
decreasing_by all_goals (simp_wf <;> omega)

theorem mergeScore_decomposition {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (ms : List (Move α β)) :
    mergeScore w shape extra q ms = (ms.map extra).sum + score w q (ms.map shape) := by
  induction ms generalizing q with
  | nil => simp [mergeScore, score]
  | cons m ms ih =>
    simp [mergeScore, moveCharge, score, ih, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm]

/-- Every permitted merge has cost at least the concrete recurrence. -/
theorem bestMerge_le {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    {as : List α} {bs : List β} {ms : List (Move α β)}
    (h : Merges as bs ms) (q : State n) :
    bestMerge w shape extra q as bs ≤ mergeScore w shape extra q ms := by
  induction h generalizing q with
  | nil => simp [bestMerge, mergeScore]
  | @left a as bs ms h ih =>
    cases bs with
    | nil =>
      simpa [bestMerge, mergeScore] using
        Nat.add_le_add_left (ih (step q (shape (.left a))))
          (moveCharge w shape extra q (.left a))
    | cons b bs =>
      rw [bestMerge, mergeScore]
      exact le_trans (min_le_left _ _) (Nat.add_le_add_left
        (ih (step q (shape (.left a)))) (moveCharge w shape extra q (.left a)))
  | @right b as bs ms h ih =>
    cases as with
    | nil =>
      simpa [bestMerge, mergeScore] using
        Nat.add_le_add_left (ih (step q (shape (.right b))))
          (moveCharge w shape extra q (.right b))
    | cons a as =>
      rw [bestMerge, mergeScore]
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
        (Nat.add_le_add_left (ih (step q (shape (.right b))))
          (moveCharge w shape extra q (.right b)))
  | @both a b as bs ms h ih =>
    rw [bestMerge, mergeScore]
    exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
      (Nat.add_le_add_left (ih (step q (shape (.both a b))))
        (moveCharge w shape extra q (.both a b)))

/-- A traceback always attains the recurrence value. -/
theorem bestMerge_attained {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    ∃ ms, Merges as bs ms ∧ bestMerge w shape extra q as bs =
      mergeScore w shape extra q ms := by
  cases as with
  | nil =>
    cases bs with
    | nil => exact ⟨[], .nil, by simp [bestMerge, mergeScore]⟩
    | cons b bs =>
      obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
        (step q (shape (.right b))) [] bs
      refine ⟨.right b :: ms, .right hm, ?_⟩
      rw [bestMerge, mergeScore, hs]
  | cons a as =>
    cases bs with
    | nil =>
      obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
        (step q (shape (.left a))) as []
      refine ⟨.left a :: ms, .left hm, ?_⟩
      rw [bestMerge, mergeScore, hs]
    | cons b bs =>
      let l := moveCharge w shape extra q (.left a) +
        bestMerge w shape extra (step q (shape (.left a))) as (b :: bs)
      let r := moveCharge w shape extra q (.right b) +
        bestMerge w shape extra (step q (shape (.right b))) (a :: as) bs
      let d := moveCharge w shape extra q (.both a b) +
        bestMerge w shape extra (step q (shape (.both a b))) as bs
      by_cases hl : l ≤ min r d
      · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
          (step q (shape (.left a))) as (b :: bs)
        refine ⟨.left a :: ms, .left hm, ?_⟩
        rw [bestMerge]
        change min l (min r d) = _
        rw [min_eq_left hl]
        simpa [l, mergeScore] using congrArg
          (fun x => moveCharge w shape extra q (.left a) + x) hs
      · have hnl : min r d ≤ l := le_of_lt (lt_of_not_ge hl)
        by_cases hr : r ≤ d
        · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
            (step q (shape (.right b))) (a :: as) bs
          refine ⟨.right b :: ms, .right hm, ?_⟩
          rw [bestMerge]
          change min l (min r d) = _
          rw [min_eq_right hnl, min_eq_left hr]
          simpa [r, mergeScore] using congrArg
            (fun x => moveCharge w shape extra q (.right b) + x) hs
        · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
            (step q (shape (.both a b))) as bs
          refine ⟨.both a b :: ms, .both hm, ?_⟩
          rw [bestMerge]
          change min l (min r d) = _
          rw [min_eq_right hnl, min_eq_right (le_of_lt (lt_of_not_ge hr))]
          simpa [d, mergeScore] using congrArg
            (fun x => moveCharge w shape extra q (.both a b) + x) hs
termination_by as.length + bs.length
decreasing_by all_goals (simp_wf <;> omega)

/-- Full optimality statement over actual profile interleavings. -/
theorem bestMerge_exact {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    IsLeast {c | ∃ ms, Merges as bs ms ∧ c = mergeScore w shape extra q ms}
      (bestMerge w shape extra q as bs) := by
  constructor
  · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra q as bs
    exact ⟨ms, hm, hs⟩
  · rintro c ⟨ms, hm, rfl⟩
    exact bestMerge_le w shape extra hm q

/-- Row-preserving column concatenation for literal profile tokens. -/
def joinColumns {p q : ℕ} (a : Column p) (b : Column q) : Column (p + q) :=
  Fin.addCases a b

def profileShape {p q : ℕ} : Move (Column p) (Column q) → Column (p + q)
  | .left a => joinColumns a (fun _ => .gap)
  | .right b => joinColumns (fun _ => .gap) b
  | .both a b => joinColumns a b

/-- Correctness specialized to fixed, literal ghost-bearing profiles. -/
theorem profileMerge_exact {p q : ℕ} (w : Penalties (p + q))
    (extra : Move (Column p) (Column q) → ℕ)
    (a : List (Column p)) (b : List (Column q)) :
    IsLeast {c | ∃ ms, Merges a b ms ∧
      c = mergeScore w profileShape extra initial ms}
      (bestMerge w profileShape extra initial a b) :=
  bestMerge_exact w profileShape extra initial a b

/-- Canonical state merging preserves every literal merge score. -/
theorem mergeScore_canonical {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q r : State n) (h : canonicalState w q = canonicalState w r)
    (ms : List (Move α β)) :
    mergeScore w shape extra q ms = mergeScore w shape extra r ms := by
  rw [mergeScore_decomposition, mergeScore_decomposition,
    equal_canonical_scores w q r h]

/-- The recurrence may be memoized on canonical states, not raw states. -/
theorem bestMerge_canonical {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q r : State n) (h : canonicalState w q = canonicalState w r)
    (as : List α) (bs : List β) :
    bestMerge w shape extra q as bs = bestMerge w shape extra r as bs := by
  obtain ⟨mq, hq, eq⟩ := bestMerge_attained w shape extra q as bs
  obtain ⟨mr, hr, er⟩ := bestMerge_attained w shape extra r as bs
  apply le_antisymm
  · calc
      bestMerge w shape extra q as bs ≤ mergeScore w shape extra q mr :=
        bestMerge_le w shape extra hr q
      _ = mergeScore w shape extra r mr := mergeScore_canonical w shape extra q r h mr
      _ = bestMerge w shape extra r as bs := er.symm
  · calc
      bestMerge w shape extra r as bs ≤ mergeScore w shape extra r mq :=
        bestMerge_le w shape extra hq r
      _ = mergeScore w shape extra q mq :=
        (mergeScore_canonical w shape extra q r h mq).symm
      _ = bestMerge w shape extra q as bs := eq.symm

theorem castAddPairOrder {p q : ℕ} (r : Pair p) :
    Fin.castAdd q r.val.1 < Fin.castAdd q r.val.2 :=
  r.property

theorem natAddPairOrder {p q : ℕ} (r : Pair q) :
    Fin.natAdd p r.val.1 < Fin.natAdd p r.val.2 :=
  Nat.add_lt_add_left r.property p

/-- Internal row pairs are not affected by profile-only padding columns. -/
def leftPair (p q : ℕ) (r : Pair p) : Pair (p + q) :=
  ⟨(Fin.castAdd q r.val.1, Fin.castAdd q r.val.2), castAddPairOrder r⟩

def rightPair (p q : ℕ) (r : Pair q) : Pair (p + q) :=
  ⟨(Fin.natAdd p r.val.1, Fin.natAdd p r.val.2), natAddPairOrder r⟩

theorem within_left_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair p) :
    ((ms.map (fun m => event (profileShape m) (leftPair p q r))).filterMap id) =
      ((as.map (fun c => event c r)).filterMap id) := by
  induction h with
  | nil => rfl
  | @left a as bs ms hm ih =>
    have he : event (profileShape (.left a : Move (Column p) (Column q)))
        (leftPair p q r) = event a r := by
      simp [profileShape, joinColumns, event, leftPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event a r <;> simpa using ih
  | @right b as bs ms hm ih =>
    simpa [profileShape, joinColumns, event, leftPair, pairEvent] using ih
  | @both a b as bs ms hm ih =>
    have he : event (profileShape (.both a b : Move (Column p) (Column q)))
        (leftPair p q r) = event a r := by
      simp [profileShape, joinColumns, event, leftPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event a r <;> simpa using ih

theorem within_right_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair q) :
    ((ms.map (fun m => event (profileShape m) (rightPair p q r))).filterMap id) =
      ((bs.map (fun c => event c r)).filterMap id) := by
  induction h with
  | nil => rfl
  | @left a as bs ms hm ih =>
    simpa [profileShape, joinColumns, event, rightPair, pairEvent] using ih
  | @right b as bs ms hm ih =>
    have he : event (profileShape (.right b : Move (Column p) (Column q)))
        (rightPair p q r) = event b r := by
      simp [profileShape, joinColumns, event, rightPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event b r <;> simpa using ih
  | @both a b as bs ms hm ih =>
    have he : event (profileShape (.both a b : Move (Column p) (Column q)))
        (rightPair p q r) = event b r := by
      simp [profileShape, joinColumns, event, rightPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event b r <;> simpa using ih

end GhostMemory
