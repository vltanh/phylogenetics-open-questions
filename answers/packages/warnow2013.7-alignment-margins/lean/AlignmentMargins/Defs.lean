module

public import Mathlib

@[expose] public section

namespace AlignmentMargins

open scoped BigOperators
open Filter

abbrev Column (X : Type*) (L : ℕ) := X → Option (Fin L)
abbrev Table (X : Type*) (L : ℕ) := List (Column X L)

def validTable {X : Type*} {L : ℕ} (table : Table X L) : Prop :=
  ∀ x : X, table.filterMap (fun c => c x) = List.finRange L

def gapless {X : Type*} (L : ℕ) : Table X L :=
  (List.finRange L).map fun k _ => some k

def firstPos {m : ℕ} (b : Fin m) : Fin (2 * m) := ⟨2 * b.val, by omega⟩

def secondPos {m : ℕ} (b : Fin m) : Fin (2 * m) := ⟨2 * b.val + 1, by omega⟩

/-- Each chosen two-site block is replaced by the three shifted columns. -/
def shifted {X : Type*} [DecidableEq X] {m : ℕ} (focal : X)
    (chosen : Finset (Fin m)) : Table X (2 * m) :=
  (List.finRange m).flatMap fun b =>
    if b ∈ chosen then
      [fun x => if x = focal then none else some (firstPos b),
       fun x => some (if x = focal then firstPos b else secondPos b),
       fun x => if x = focal then some (secondPos b) else none]
    else [fun _ => some (firstPos b), fun _ => some (secondPos b)]

noncomputable def matching {X : Type*} {L : ℕ} (table : Table X L)
    (i j : X) : Finset (Fin L × Fin L) := by
  classical
  exact Finset.univ.filter fun p =>
    ∃ c ∈ table, c i = some p.1 ∧ c j = some p.2

noncomputable def pairedScore {X : Type*} {q L : ℕ} (symbols : X → Fin L → Fin q)
    (table : Table X L) (i j : X) : ℝ :=
  let m := matching table i j
  (∑ p ∈ m, if symbols i p.1 = symbols j p.2 then (1 : ℝ) else -1 / (q - 1 : ℝ)) /
    m.card

noncomputable def tcCount {X : Type*} {L : ℕ} (table : Table X L) : ℕ := by
  classical
  exact ((gapless (X := X) L).filter (fun c => c ∈ table)).length

noncomputable def projectionError {L : ℕ} (A H : Finset (Fin L × Fin L)) : ℝ :=
  1 - (A ∩ H).card / (max A.card H.card : ℝ)

noncomputable def mismatchMean {L : ℕ} (A : Finset (Fin L × Fin L))
    (different : Fin L × Fin L → Bool) : ℝ :=
  (A.filter fun p => different p = true).card / (A.card : ℝ)

noncomputable def score {q : ℕ} (x y : Fin q) : ℝ :=
  if x = y then 1 else -1 / (q - 1 : ℝ)

noncomputable def blockChange (q : ℕ) (flag : Bool) : ℝ :=
  if flag then 1 / (q - 1 : ℝ) else -1

/-- A rooted encoding of an unrooted binary tree. The root has three children. -/
structure Model (n : ℕ) where
  k : ℕ
  root : Fin k
  parent : Fin k → Option (Fin k)
  uniqueRoot : ∀ v, parent v = none ↔ v = root
  ordered : ∀ c p, parent c = some p → p < c
  tip : Fin n ↪ Fin k
  leaves : ∀ v, (∃ i, tip i = v) ↔ ¬ ∃ c, parent c = some v
  binary : ∀ v, (¬ ∃ i, tip i = v) →
    (Finset.univ.filter fun c => parent c = some v).card = if v = root then 3 else 2
  theta : Fin k → ℝ
  positive : ∀ v, 0 < theta v
  belowOne : ∀ v, theta v < 1

def below {n : ℕ} (M : Model n) (v : Fin M.k) (i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => M.parent c = some p) v (M.tip i)

noncomputable def splitSide {n : ℕ} (M : Model n) (v : Fin M.k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (below M v)

def hasSplit {n : ℕ} (M : Model n) (A : Finset (Fin n)) : Prop :=
  ∃ v, v ≠ M.root ∧ (A = splitSide M v ∨ A = Finset.univ \ splitSide M v)

def internalSplit {n : ℕ} (M : Model n) (A : Finset (Fin n)) : Prop :=
  2 ≤ A.card ∧ A.card + 2 ≤ n ∧ hasSplit M A

noncomputable def corr {n : ℕ} (M : Model n) (i j : Fin n) : ℝ := by
  classical
  exact ∏ v : Fin M.k, if (i ∈ splitSide M v) ≠ (j ∈ splitSide M v) then M.theta v else 1

noncomputable def equalInput {q : ℕ} (theta : ℝ) (a b : Fin q) : ℝ :=
  (if a = b then theta else 0) + (1 - theta) / q

noncomputable def siteMass {n q : ℕ} (M : Model n) (s : Fin n → Fin q) : ℝ := by
  classical
  exact ∑ z : Fin M.k → Fin q, if ∀ k, z (M.tip k) = s k then
    (1 / (q : ℝ)) * ∏ v : Fin M.k,
      match M.parent v with
      | none => 1
      | some p => equalInput (M.theta v) (z p) (z v)
    else 0

noncomputable def frequency {n q : ℕ} (stream : ℕ → Fin n → Fin q)
    (x y : Fin n → Fin q) (m : ℕ) : ℝ := by
  classical
  exact ((Finset.range m).filter fun b => stream (2*b) = x ∧
    stream (2*b+1) = y).card / (m : ℝ)

/-- The convergence properties supplied by the two strong laws used in Theorem 2. -/
def regular {n q : ℕ} (M : Model n) (stream : ℕ → Fin n → Fin q) : Prop :=
  (∀ i j, Tendsto
    (fun m : ℕ => (∑ k ∈ Finset.range (2*m), score (stream k i) (stream k j)) /
      (2*m : ℕ)) atTop (nhds (corr M i j))) ∧
  (∀ x y, Tendsto (frequency stream x y) atTop (nhds (siteMass M x * siteMass M y)))

def toRows {n q : ℕ} (stream : ℕ → Fin n → Fin q) (L : ℕ) :
    Fin n → Fin L → Fin q := fun i k => stream k.val i

def scoresEqual {X : Type*} {L : ℕ} (A B : Table X L) : Prop :=
  tcCount A = tcCount B ∧ ∀ (i j : X), i ≠ j →
    (matching A i j).card = (matching B i j).card ∧
    (matching A i j ∩ matching (gapless L) i j).card =
      (matching B i j ∩ matching (gapless L) i j).card

noncomputable def correction (q : ℕ) (p : ℝ) : ℝ :=
  -Real.log (1 - (q : ℝ) / (q - 1 : ℝ) * p)

def quartetCert {X : Type*} (low high : X → X → ℝ) (a b c d : X) : Prop :=
  high a b + high c d < min (low a c + low b d) (low a d + low b c)

def spans {X : Type*} (A : Set X) (edges : X → X → Prop) : Prop :=
  (∀ x y, edges x y → x ∈ A ∧ y ∈ A ∧ x ≠ y) ∧
  (∀ x y, x ∈ A → y ∈ A → Relation.ReflTransGen edges x y)

noncomputable def modelDistance {n : ℕ} (M : Model n) (i j : Fin n) : ℝ :=
  -Real.log (corr M i j)

end AlignmentMargins
