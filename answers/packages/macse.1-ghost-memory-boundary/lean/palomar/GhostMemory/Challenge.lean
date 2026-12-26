import Mathlib

/-! Independent target specification for the explicit ghost-transparent model.
The holes below are intentional Palomar challenge holes. They are not proofs.
No local proof library or Solution is imported. -/
namespace GhostMemory
open scoped BigOperators
noncomputable section

inductive Cell where
  | ghost | gap | residue
  deriving DecidableEq, Fintype

inductive Mode where
  | base | left | right
  deriving DecidableEq, Fintype

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

abbrev Column (n : ℕ) := Fin n → Cell

abbrev State (n : ℕ) := Pair n → Mode

/-- `none` is transparent, including a double gap. -/

def pairEvent : Cell → Cell → Option Mode
  | .residue, .residue => some .base
  | .residue, .gap => some .left
  | .gap, .residue => some .right
  | _, _ => none

def event {n : ℕ} (c : Column n) (p : Pair n) : Option Mode :=
  pairEvent (c p.val.1) (c p.val.2)

def step {n : ℕ} (q : State n) (c : Column n) : State n :=
  fun p => (event c p).getD (q p)

def run {n : ℕ} (q : State n) : List (Column n) → State n
  | [] => q
  | c :: cs => run (step q c) cs

def initial {n : ℕ} : State n := fun _ => .base

structure Penalties (n : ℕ) where
  leftOpen : Pair n → ℕ
  rightOpen : Pair n → ℕ
  leftExtend : Pair n → ℕ
  rightExtend : Pair n → ℕ

def opening {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftOpen p
  | .right => w.rightOpen p

def extension {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftExtend p
  | .right => w.rightExtend p

def eventCost {n : ℕ} (w : Penalties n) (p : Pair n)
    (old : Mode) : Option Mode → ℕ
  | none => 0
  | some new => extension w p new + if old = new then 0 else opening w p new

def charge {n : ℕ} (w : Penalties n) (q : State n) (c : Column n) : ℕ :=
  ∑ p, eventCost w p (q p) (event c p)

def score {n : ℕ} (w : Penalties n) (q : State n) : List (Column n) → ℕ
  | [] => 0
  | c :: cs => charge w q c + score w (step q c) cs

/-- Write a chosen state to just one row pair. -/

def privateColumn {n : ℕ} (p : Pair n) (m : Mode) : Column n :=
  fun i => if i = p.val.1 then (if m = .right then .gap else .residue)
    else if i = p.val.2 then (if m = .left then .gap else .residue)
    else .ghost

/-- Zero-opening modes are continuation-equivalent to the base mode. -/

def canonical {n : ℕ} (w : Penalties n) (p : Pair n) (m : Mode) : Mode :=
  if opening w p m = 0 then .base else m

def canonicalState {n : ℕ} (w : Penalties n) (q : State n) : State n :=
  fun p => canonical w p (q p)

abbrev Relevant (n : ℕ) (w : Penalties n) (p : Pair n) :=
  {m : Mode // m = .base ∨ opening w p m ≠ 0}

abbrev CanonicalStates (n : ℕ) (w : Penalties n) :=
  (p : Pair n) → Relevant n w p

/-- The exact semantic requirement on any streaming continuation memory. -/

structure ContinuationMemory (n : ℕ) (w : Penalties n) (S : Type*) where
  encode : List (Column n) → S
  sufficient : ∀ h k, encode h = encode k → ∀ tail,
    score w (run initial h) tail = score w (run initial k) tail

def program {n : ℕ} (q : State n) : List (Column n) :=
  (Finset.univ : Finset (Pair n)).toList.map (fun p => privateColumn p (q p))

def scalarScore {n : ℕ} (w : Penalties n) (p : Pair n) :
    Mode → List (Option Mode) → ℕ
  | _, [] => 0
  | old, e :: es => eventCost w p old e + scalarScore w p (e.getD old) es

def visibleScore {n : ℕ} (w : Penalties n) (p : Pair n) :
    Mode → List Mode → ℕ
  | _, [] => 0
  | old, m :: ms => eventCost w p old (some m) + visibleScore w p m ms

def canonicalMemory {n : ℕ} (w : Penalties n) (q : State n) : CanonicalStates n w :=
  fun p => ⟨canonical w p (q p), by
    unfold canonical
    by_cases h : opening w p (q p) = 0
    · simp [h]
    · simp [h]⟩

/-- The quotient is implementable as a sufficient continuation memory. -/

def crossPair (p q : ℕ) (x : Fin p × Fin q) : Pair (p + q) :=
  ⟨(⟨x.1.val, lt_of_lt_of_le x.1.isLt (Nat.le_add_right p q)⟩,
    ⟨p + x.2.val, Nat.add_lt_add_left x.2.isLt p⟩),
    show x.1.val < p + x.2.val from lt_of_lt_of_le x.1.isLt (Nat.le_add_right p x.2.val)⟩

def crossPairs (p q : ℕ) : Finset (Pair (p + q)) :=
  Finset.univ.image (crossPair p q)

def Ordinary {n : ℕ} (c : Column n) : Prop :=
  ∀ i, c i ≠ .ghost

def OrdinaryHistory {n : ℕ} (h : List (Column n)) : Prop :=
  ∀ c ∈ h, Ordinary c

def timeMode (a b : ℕ) : Mode :=
  if a = b then .base else if b < a then .left else .right

def timeState {n : ℕ} (τ : Fin n → ℕ) : State n :=
  fun p => timeMode (τ p.val.1) (τ p.val.2)

def stamp {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) (c : Column n) : Fin n → ℕ :=
  fun i => if c i = .residue then t else τ i

def timestampsFrom {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) :
    List (Column n) → Fin n → ℕ
  | [] => τ
  | c :: cs => timestampsFrom (t + 1) (stamp t τ c) cs

def clockColumn {n : ℕ} (τ : Fin n → ℕ) (t : ℕ) : Column n :=
  fun i => if τ i = t then .residue else .gap

def clockHistory {n : ℕ} (τ : Fin n → ℕ) : ℕ → List (Column n)
  | 0 => []
  | b + 1 => clockHistory τ b ++ [clockColumn τ (b + 1)]

def clippedTime {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) : Fin n → ℕ :=
  fun i => if τ i ≤ b then τ i else 0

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

def joinColumns {p q : ℕ} (a : Column p) (b : Column q) : Column (p + q) :=
  Fin.addCases a b

def profileShape {p q : ℕ} : Move (Column p) (Column q) → Column (p + q)
  | .left a => joinColumns a (fun _ => .gap)
  | .right b => joinColumns (fun _ => .gap) b
  | .both a b => joinColumns a b

/-- Correctness specialized to fixed, literal ghost-bearing profiles. -/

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


theorem private_event {n : ℕ} (p q : Pair n) (m : Mode) :
    event (privateColumn p m) q = if q = p then some m else none := by
  sorry

theorem run_program {n : ℕ} (target start : State n) :
    run start (program target) = target := by
  sorry

theorem score_projection {n : ℕ} (w : Penalties n) (q : State n)
    (cs : List (Column n)) :
    score w q cs = ∑ p, visibleScore w p (q p)
      ((cs.map (fun c => event c p)).filterMap id) := by
  sorry

theorem run_append {n : ℕ} (q : State n) (a b : List (Column n)) :
    run q (a ++ b) = run (run q a) b := by
  sorry

theorem score_append {n : ℕ} (w : Penalties n) (q : State n)
    (a b : List (Column n)) :
    score w q (a ++ b) = score w q a + score w (run q a) b := by
  sorry

theorem continuation_iff {n : ℕ} (w : Penalties n) (q r : State n) :
    (∀ cs, score w q cs = score w r cs) ↔
      canonicalState w q = canonicalState w r := by
  sorry

theorem canonical_card {n : ℕ} (w : Penalties n) :
    Fintype.card (CanonicalStates n w) = ∏ p : Pair n,
      (1 + (if w.leftOpen p = 0 then 0 else 1) +
        (if w.rightOpen p = 0 then 0 else 1)) := by
  sorry

theorem memory_card_lower {n : ℕ} (w : Penalties n) (S : Type*) [Fintype S]
    (mem : ContinuationMemory n w S) :
    (∏ p : Pair n, (1 + (if w.leftOpen p = 0 then 0 else 1) +
      (if w.rightOpen p = 0 then 0 else 1))) ≤ Fintype.card S := by
  sorry

theorem positive_card {n : ℕ} (w : Penalties n)
    (hl : ∀ p, w.leftOpen p ≠ 0) (hr : ∀ p, w.rightOpen p ≠ 0) :
    Fintype.card (CanonicalStates n w) = 3 ^ (n * (n - 1) / 2) := by
  sorry

theorem pair_card (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) / 2 := by
  sorry

theorem supported_card {n : ℕ} (w : Penalties n) (active : Finset (Pair n))
    (hin : ∀ p ∈ active, w.leftOpen p ≠ 0 ∧ w.rightOpen p ≠ 0)
    (hout : ∀ p ∉ active, w.leftOpen p = 0 ∧ w.rightOpen p = 0) :
    Fintype.card (CanonicalStates n w) = 3 ^ active.card := by
  sorry

theorem cross_profile_card (p q : ℕ) (w : Penalties (p + q))
    (hin : ∀ r ∈ crossPairs p q, w.leftOpen r ≠ 0 ∧ w.rightOpen r ≠ 0)
    (hout : ∀ r ∉ crossPairs p q, w.leftOpen r = 0 ∧ w.rightOpen r = 0) :
    Fintype.card (CanonicalStates (p + q) w) = 3 ^ (p * q) := by
  sorry

theorem no_fixed_window {n : ℕ} (w : Penalties n) (p : Pair n)
    (hp : w.leftOpen p ≠ 0) (k : ℕ) :
    ∃ a b : List (Column n), a.length = k + 1 ∧ b.length = k + 1 ∧
      a.drop 1 = b.drop 1 ∧
      (∀ c ∈ a, ∃ i, c i = .residue) ∧
      (∀ c ∈ b, ∃ i, c i = .residue) ∧
      score w (run initial a) [privateColumn p .left] ≠
        score w (run initial b) [privateColumn p .left] := by
  sorry

theorem ordinary_reachable_iff {n : ℕ} (q : State n) :
    (∃ h, OrdinaryHistory h ∧ run initial h = q) ↔
      ∃ τ : Fin n → ℕ, timeState τ = q := by
  sorry

theorem ordinary_no_strict_cycle {n : ℕ} (h : List (Column n))
    (ho : OrdinaryHistory h) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ¬ (run initial h ⟨(i, j), hij⟩ = .left ∧
      run initial h ⟨(j, k), hjk⟩ = .left ∧
      run initial h ⟨(i, k), lt_trans hij hjk⟩ = .right) := by
  sorry

theorem mergeScore_decomposition {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (ms : List (Move α β)) :
    mergeScore w shape extra q ms = (ms.map extra).sum + score w q (ms.map shape) := by
  sorry

theorem bestMerge_le {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    {as : List α} {bs : List β} {ms : List (Move α β)}
    (h : Merges as bs ms) (q : State n) :
    bestMerge w shape extra q as bs ≤ mergeScore w shape extra q ms := by
  sorry

theorem bestMerge_attained {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    ∃ ms, Merges as bs ms ∧ bestMerge w shape extra q as bs =
      mergeScore w shape extra q ms := by
  sorry

theorem bestMerge_exact {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    IsLeast {c | ∃ ms, Merges as bs ms ∧ c = mergeScore w shape extra q ms}
      (bestMerge w shape extra q as bs) := by
  sorry

theorem bestMerge_canonical {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q r : State n) (h : canonicalState w q = canonicalState w r)
    (as : List α) (bs : List β) :
    bestMerge w shape extra q as bs = bestMerge w shape extra r as bs := by
  sorry

theorem profileMerge_exact {p q : ℕ} (w : Penalties (p + q))
    (extra : Move (Column p) (Column q) → ℕ)
    (a : List (Column p)) (b : List (Column q)) :
    IsLeast {c | ∃ ms, Merges a b ms ∧
      c = mergeScore w profileShape extra initial ms}
      (bestMerge w profileShape extra initial a b) := by
  sorry

theorem within_left_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair p) :
    ((ms.map (fun m => event (profileShape m) (leftPair p q r))).filterMap id) =
      ((as.map (fun c => event c r)).filterMap id) := by
  sorry

theorem within_right_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair q) :
    ((ms.map (fun m => event (profileShape m) (rightPair p q r))).filterMap id) =
      ((bs.map (fun c => event c r)).filterMap id) := by
  sorry

end
end GhostMemory
