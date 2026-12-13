/- Draft declaration targets. Lean and Comparator execution are deferred. -/
import Mathlib

noncomputable section
set_option autoImplicit false

namespace EditLookupChallenge

open scoped BigOperators

universe u v

structure Factors where
  substitution : ℝ
  deletion : ℝ
  insertion : ℝ

def Factors.bounded (f : Factors) : Prop :=
  0 ≤ f.substitution ∧ f.substitution < 1 ∧
  0 ≤ f.deletion ∧ f.deletion < 1 ∧
  0 ≤ f.insertion ∧ f.insertion < 1

def Factors.positive (f : Factors) : Prop :=
  0 < f.substitution ∧ 0 < f.deletion ∧ 0 < f.insertion

def Factors.rho (f : Factors) : ℝ := max f.substitution (max f.deletion f.insertion)

/-- Normalization by the correct-emission probability and the common termination factor. -/
def Factors.channel (s : ℕ) (pI pD pS : ℝ) : Factors :=
  ⟨pS / (((s - 1 : ℕ) : ℝ) * (1 - pS)), pD, pI / ((s : ℝ) * (1 - pI - pD) * (1 - pS))⟩

inductive Step («Σ» : Type u) where
  | pair (reference query : «Σ»)
  | delete (reference : «Σ»)
  | insert (query : «Σ»)

def Step.source {«Σ» : Type u} : Step «Σ» → Option «Σ»
  | .pair a _ => some a
  | .delete a => some a
  | .insert _ => none

def Step.target {«Σ» : Type u} : Step «Σ» → Option «Σ»
  | .pair _ b => some b
  | .delete _ => none
  | .insert b => some b

def Step.weight {«Σ» : Type u} [DecidableEq «Σ»] (f : Factors) : Step «Σ» → ℝ
  | .pair a b => if a = b then 1 else f.substitution
  | .delete _ => f.deletion
  | .insert _ => f.insertion

def Step.edits {«Σ» : Type u} [DecidableEq «Σ»] : Step «Σ» → ℕ
  | .pair a b => if a = b then 0 else 1
  | .delete _ => 1
  | .insert _ => 1

abbrev Trace («Σ» : Type u) := List (Step «Σ»)

def traceWord {«Σ» : Type u} (t : Trace «Σ») : List «Σ» := t.filterMap Step.source

def traceQuery {«Σ» : Type u} (t : Trace «Σ») : List «Σ» := t.filterMap Step.target

def traceWeight {«Σ» : Type u} [DecidableEq «Σ»] (f : Factors) (t : Trace «Σ») : ℝ :=
  (t.map (Step.weight f)).prod

def traceEdits {«Σ» : Type u} [DecidableEq «Σ»] (t : Trace «Σ») : ℕ := (t.map Step.edits).sum

/-- Inverse monotone traces with a depth budget and a separate edit budget. -/
def inverseTraces {«Σ» : Type u} [DecidableEq «Σ»] (alphabet : List «Σ») :
    ℕ → ℕ → List «Σ» → List (Trace «Σ»)
  | 0, _, q => if q.isEmpty then [[]] else []
  | fuel + 1, r, q =>
    let deletions := if r = 0 then [] else alphabet.flatMap fun a =>
      (inverseTraces alphabet fuel (r - 1) q).map fun t => Step.delete a :: t
    match q with
    | [] => [] :: deletions
    | b :: rest =>
      let «matches» := (inverseTraces alphabet fuel r rest).map fun t => Step.pair b b :: t
      let edits := if r = 0 then [] else
        let suffix := inverseTraces alphabet fuel (r - 1) rest
        (suffix.map fun t => Step.insert b :: t) ++
          (alphabet.filter (fun a => decide (a ≠ b))).flatMap (fun a =>
            suffix.map fun t => Step.pair a b :: t)
      «matches» ++ edits ++ deletions

/-- Probability of the terminated trace before normalization. -/
noncomputable def traceProbability {«Σ» : Type u} [DecidableEq «Σ»]
    (s : ℕ) (pI pD pS : ℝ) (t : Trace «Σ») : ℝ :=
  (1 - pI) * (t.map fun move => match move with
    | .pair a b => (1 - pI - pD) * (if a = b then 1 - pS else pS / ((s - 1 : ℕ) : ℝ))
    | .insert _ => pI / (s : ℝ)
    | .delete _ => pD).prod

/-- The exact floor-pruning radius hypothesis, with the zero-error case included. -/
def IsRadius (f : Factors) (eps : ℝ) (r : ℕ) : Prop :=
  eps < f.rho ^ r ∧ f.rho ^ (r + 1) ≤ eps

/-- Branch scores include zero for the empty reference word. -/
def ValidScores {«Σ» : Type u} {Y : Type v} (S : Y → List «Σ» → ℝ) : Prop :=
  (∀ y w, 0 ≤ S y w ∧ S y w ≤ 1) ∧ ∀ y, S y [] = 0

/-- Each sparse posting is present precisely when the unthresholded score exceeds the floor. -/
def IsThresholdTable {«Σ» : Type u} {Y : Type v} (S : Y → List «Σ» → ℝ)
    (idx : List «Σ» → Y → Option ℝ) (eps : ℝ) : Prop :=
  ∀ w y, idx w y = if eps < S y w then some (S y w) else none

/-- Supremum over weighted compatible traces, with the paper's common floor. -/
noncomputable def exactScore {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (eps : ℝ) (f : Factors) (y : Y) (q : List «Σ») : ℝ :=
  sSup {z | z = eps ∨ ∃ t : Trace «Σ», traceQuery t = q ∧
    z = S y (traceWord t) * traceWeight f t}

/-- The largest product from the bounded set of probed keys and their stored postings. -/
noncomputable def lookupScore {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (idx : List «Σ» → Y → Option ℝ) (eps : ℝ) (f : Factors) (r : ℕ)
    (y : Y) (q : List «Σ») : ℝ :=
  sSup {z | z = eps ∨ ∃ t : Trace «Σ», ∃ score : ℝ,
    traceQuery t = q ∧ traceEdits t ≤ r ∧ eps < traceWeight f t ∧
    traceWord t ≠ [] ∧ idx (traceWord t) y = some score ∧ z = score * traceWeight f t}

def activeKeys {«Σ» : Type u} [DecidableEq «Σ»]
    (eps : ℝ) (f : Factors) (r : ℕ) (q : List «Σ») : Set (List «Σ») :=
  {w | w ≠ [] ∧ ∃ t : Trace «Σ», traceQuery t = q ∧ traceWord t = w ∧
    traceEdits t ≤ r ∧ eps < traceWeight f t}

noncomputable def readScore {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (eps : ℝ) (f : Factors) (k : ℕ) (y : Y) (read : List «Σ») : ℝ :=
  (∑ i ∈ Finset.range (read.length + 1 - k),
    Real.log (exactScore S eps f y ((read.drop i).take k))) / k

inductive ReadEdits {«Σ» : Type u} (x : List «Σ») : List «Σ» → ℕ → ℕ → Prop where
  | refl : ReadEdits x x 0 0
  | substitute {p tail : List «Σ»} {a b : «Σ»} {u v : ℕ} :
      ReadEdits x (p ++ (a :: tail)) u v → a ≠ b →
      ReadEdits x (p ++ (b :: tail)) (u + 1) v
  | insert {p tail : List «Σ»} {a : «Σ»} {u v : ℕ} :
      ReadEdits x (p ++ tail) u v → ReadEdits x (p ++ (a :: tail)) u (v + 1)
  | delete {p tail : List «Σ»} {a : «Σ»} {u v : ℕ} :
      ReadEdits x (p ++ (a :: tail)) u v → ReadEdits x (p ++ tail) u (v + 1)

noncomputable def substitutionBound (eps : ℝ) (f : Factors) : ℝ :=
  min (-Real.log eps) (-Real.log f.substitution)

noncomputable def gapBound (eps : ℝ) (f : Factors) (k : ℕ) : ℝ :=
  (((k - 1 : ℕ) : ℝ) * min (-Real.log eps) (-Real.log (f.deletion * f.insertion)) - Real.log eps) / k

noncomputable def editBound (eps : ℝ) (f : Factors) (k u v : ℕ) : ℝ :=
  u * substitutionBound eps f + v * gapBound eps f k

namespace Demo

/-- The example uses A=0, C=1, G=2, T=3 and branch one=false. -/
def column (y : Bool) (i : ℕ) (a : Fin 4) : ℝ :=
  if i = 5 then
    if y then if a = 0 then 1/1000 else if a = 1 then 999/1000 else 0
    else if a = 1 then 1 else 0
  else if y && (i == 0 || i == 10) then
    if a = 0 ∨ a = 2 then 1/2 else 0
  else if a = 0 then 1 else 0

noncomputable def scores (y : Bool) (w : List (Fin 4)) : ℝ :=
  if 9 ≤ w.length ∧ w.length ≤ 11 then
    ((List.range (12 - w.length)).map fun i =>
      ∏ j ∈ Finset.range w.length, column y (i+j) (w[j]?.getD 0)).foldl max 0
  else 0

def floorScore : ℝ := (3/8)^10

def channel : Factors := Factors.channel 4 (1/200) (1/200) (1/100)

def query : List (Fin 4) := List.replicate 10 0

end Demo

/-- Section 1, factorization of the probability of an observed-word trace. -/
theorem trace_probability_normalization {«Σ» : Type u} [DecidableEq «Σ»]
    (s : ℕ) (pI pD pS : ℝ) (t : Trace «Σ») (hs : 2 ≤ s)
    (hm : 0 < 1 - pI - pD) (hp : 0 < 1 - pS) :
    traceProbability s pI pD pS t =
      (1 - pI) * ((1 - pI - pD) * (1 - pS)) ^ (traceQuery t).length *
        traceWeight (Factors.channel s pI pD pS) t := by
  sorry

/-- Theorem 1, completeness and feasibility of the inverse trace scan before score pruning. -/
theorem scan_characterization {«Σ» : Type u} [DecidableEq «Σ»]
    (alphabet : List «Σ») (halphabet : ∀ a : «Σ», a ∈ alphabet)
    (q : List «Σ») (r : ℕ) (t : Trace «Σ») :
    t ∈ inverseTraces alphabet (q.length + r) r q ↔
      traceQuery t = q ∧ traceEdits t ≤ r := by
  sorry

/-- Theorem 1, exact sparse lookup. -/
theorem sparse_lookup_exact {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (idx : List «Σ» → Y → Option ℝ)
    (eps : ℝ) (f : Factors) (r : ℕ) (y : Y) (q : List «Σ»)
    (hS : ValidScores S) (htable : IsThresholdTable S idx eps)
    (hfloor : 0 < eps ∧ eps < 1) (hf : f.bounded) (hr : IsRadius f eps r) :
    lookupScore idx eps f r y q = exactScore S eps f y q := by
  sorry

/-- Theorem 1, the only index lengths used. -/
theorem active_length_bound {«Σ» : Type u} [DecidableEq «Σ»]
    (eps : ℝ) (f : Factors) (r : ℕ) (q w : List «Σ») (hw : w ∈ activeKeys eps f r q) :
    w.length ≤ q.length + r ∧ q.length ≤ w.length + r := by
  sorry

/-- Theorem 1, the general bound on the number of keys. -/
theorem active_key_bound {«Σ» : Type u} [DecidableEq «Σ»] [Fintype «Σ»]
    (eps : ℝ) (f : Factors) (r : ℕ) (q : List «Σ») :
    (activeKeys eps f r q).Finite ∧ (activeKeys eps f r q).ncard ≤
      ∑ e ∈ Finset.range (r + 1), (q.length + e).choose e * (2 * Fintype.card «Σ»)^e := by
  sorry

/-- Theorem 1, the specialized one-edit bound. -/
theorem one_edit_key_bound {«Σ» : Type u} [DecidableEq «Σ»] [Fintype «Σ»]
    (eps : ℝ) (f : Factors) (q : List «Σ») (hs : 2 ≤ Fintype.card «Σ») :
    (activeKeys eps f 1 q).ncard ≤ 1 + Fintype.card «Σ» * (2 * q.length + 1) := by
  sorry

/-- Theorem 2, the single-branch read perturbation bound. -/
theorem stable_read_score {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (eps : ℝ) (f : Factors) (k u v : ℕ)
    (x x' : List «Σ») (y : Y) (hS : ValidScores S) (hk : 0 < k)
    (hfloor : 0 < eps ∧ eps < 1) (hf : f.bounded) (hpos : f.positive)
    (hedit : ReadEdits x x' u v) :
    |readScore S eps f k y x - readScore S eps f k y x'| ≤ editBound eps f k u v := by
  sorry

/-- Theorem 2, unique top branch when its margin exceeds twice the bound. -/
theorem stable_winner {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (eps : ℝ) (f : Factors) (k u v : ℕ)
    (x x' : List «Σ») (y : Y) (hS : ValidScores S) (hk : 0 < k)
    (hfloor : 0 < eps ∧ eps < 1) (hf : f.bounded) (hpos : f.positive)
    (hedit : ReadEdits x x' u v)
    (margin : ∀ z, z ≠ y →
        2 * editBound eps f k u v < readScore S eps f k y x - readScore S eps f k z x) :
    ∀ z, z ≠ y → readScore S eps f k z x' < readScore S eps f k y x' := by
  sorry

/-- The zero-error specialization following equation (1). -/
theorem zero_errors {«Σ» : Type u} {Y : Type v} [DecidableEq «Σ»]
    (S : Y → List «Σ» → ℝ) (eps : ℝ) (y : Y) (q : List «Σ»)
    (hS : ValidScores S) (hfloor : 0 < eps ∧ eps < 1) :
    exactScore S eps ⟨0,0,0⟩ y q = max eps (S y q) := by
  sorry

/-- Example 1, a length-changing trace reverses the exact-word ordering. -/
theorem gap_example :
    IsRadius Demo.channel Demo.floorScore 1 ∧
    exactScore Demo.scores Demo.floorScore ⟨0,0,0⟩ false Demo.query = Demo.floorScore ∧
    exactScore Demo.scores Demo.floorScore ⟨0,0,0⟩ true Demo.query = 1/2000 ∧
    exactScore Demo.scores Demo.floorScore Demo.channel false Demo.query = 1/200 ∧
    exactScore Demo.scores Demo.floorScore Demo.channel true Demo.query < 1/200 := by
  sorry

end EditLookupChallenge
