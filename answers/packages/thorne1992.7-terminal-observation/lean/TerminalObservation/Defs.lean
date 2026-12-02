module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace TerminalObservation

-- BEGIN SHARED DEFINITIONS
variable {A S K L : Type*} [Fintype A] [Fintype S] [Fintype K] [Fintype L]

abbrev Joint (S K L : Type*) := S × K × L
abbrev Tokens (A : Type*) := Option A × Option A

structure Source (A S : Type*) where
  initial : S → ℝ
  stop : S → ℝ
  emit : S → S → Tokens A → ℝ

structure Channel (A K : Type*) where
  initial : K → ℝ
  move : K → K → A → Bool → ℝ

def sourceMatrix (P : Source A S) : Matrix S S ℝ :=
  fun s t => ∑ ab : Tokens A, P.emit s t ab

def stochasticSource [DecidableEq S] (P : Source A S) : Prop :=
  (∀ s, 0 ≤ P.initial s ∧ 0 ≤ P.stop s) ∧
  (∀ s t ab, 0 ≤ P.emit s t ab) ∧
  (∀ s t, P.emit s t (none, none) = 0) ∧
  (∑ s, P.initial s) = 1 ∧
  (∀ s, P.stop s + ∑ t, sourceMatrix P s t = 1) ∧
  ∀ s, Filter.Tendsto (fun n : ℕ => ∑ t, (sourceMatrix P ^ n) s t)
    Filter.atTop (nhds 0)

def stochasticChannel (Q : Channel A K) : Prop :=
  (∀ s, 0 ≤ Q.initial s) ∧ (∑ s, Q.initial s) = 1 ∧
  (∀ s t a b, 0 ≤ Q.move s t a b) ∧
  ∀ s a, (∑ t, (Q.move s t a false + Q.move s t a true)) = 1

def maskWeight (Q : Channel A K) (s : K) : List (A × Bool) → ℝ
  | [] => 1
  | (a, keep) :: rest => ∑ t, Q.move s t a keep * maskWeight Q t rest

def contiguous (Q : Channel A K) : Prop :=
  ∀ inputMask : List (A × Bool),
    0 < (∑ s, Q.initial s * maskWeight Q s inputMask) →
      ¬ List.Sublist [true, false, true] (inputMask.map Prod.snd)

def cropMove (Q : Channel A K) (s t : K) (a : Option A) (keep : Bool) : ℝ :=
  match a with
  | some x => Q.move s t x keep
  | none => if s = t ∧ keep = false then 1 else 0

structure Column (A J : Type*) where
  origin : J
  target : J
  full : Tokens A
  keep : Bool × Bool
  deriving Fintype

def output {J : Type*} (edge : Column A J) : Tokens A :=
  (if edge.keep.1 then edge.full.1 else none,
   if edge.keep.2 then edge.full.2 else none)

inductive Side where
  | left
  | right
  deriving DecidableEq, Fintype

inductive Status where
  | paired
  | absent
  | censored
  deriving DecidableEq, Fintype

def tape {X : Type*} (r : Side) (pair : X × X) : X :=
  match r with | .left => pair.1 | .right => pair.2

def other (r : Side) : Side :=
  match r with | .left => .right | .right => .left

def status {J : Type*} (r : Side) (edge : Column A J) : Option Status :=
  match tape r (output edge), tape (other r) (output edge),
      tape (other r) edge.full with
  | none, _, _ => none
  | some _, some _, _ => some .paired
  | some _, none, none => some .absent
  | some _, none, some _ => some .censored

def jointInitial (P : Source A S) (Q : Channel A K) (R : Channel A L)
    (j : Joint S K L) : ℝ :=
  P.initial j.1 * Q.initial j.2.1 * R.initial j.2.2

def jointStop (P : Source A S) (j : Joint S K L) : ℝ := P.stop j.1

def edgeWeight (P : Source A S) (Q : Channel A K) (R : Channel A L)
    (edge : Column A (Joint S K L)) : ℝ :=
  P.emit edge.origin.1 edge.target.1 edge.full *
    cropMove Q edge.origin.2.1 edge.target.2.1 edge.full.1 edge.keep.1 *
    cropMove R edge.origin.2.2 edge.target.2.2 edge.full.2 edge.keep.2

def weights {J : Type*} [Fintype J] (w : Column A J → ℝ)
    (filter : Column A J → Prop) : Matrix J J ℝ :=
  fun s t => ∑ e : Column A J,
    if e.origin = s ∧ e.target = t ∧ filter e then w e else 0

abbrev Cell := ℕ × ℕ

def advance : List Cell := [(1, 0), (0, 1), (1, 1)]

def tokenAt (x : List A) (y : List A) (i j : Cell) : Tokens A :=
  (if j.1 = i.1 then none else x[i.1]?,
   if j.2 = i.2 then none else y[i.2]?)

def moves (m n : ℕ) (i j : Cell) : Prop :=
  ∃ a ∈ advance, j = (i.1 + a.1, i.2 + a.2) ∧ j.1 ≤ m ∧ j.2 ≤ n

def walkWeight {J : Type*} (w : Column A J → ℝ) (t : J → ℝ) (s : J) :
    List (Column A J) → ℝ
  | [] => t s
  | e :: es => if s = e.origin then w e * walkWeight w t e.target es else 0

def pathWeight {J : Type*} [Fintype J] (u t : J → ℝ) (w : Column A J → ℝ)
    (path : List (Column A J)) : ℝ :=
  ∑ s, u s * walkWeight w t s path

def emitList {J : Type*} (path : List (Column A J)) (r : Side) : List A :=
  path.filterMap (fun e => tape r (output e))

def markList {J : Type*} (path : List (Column A J)) (r : Side) : List Status :=
  path.filterMap (status r)

def observedMass {J : Type*} [Fintype J] (u t : J → ℝ) (w : Column A J → ℝ)
    (x y : List A) (event : List (Column A J) → Prop) : ℝ :=
  ∑' path : List (Column A J),
    if emitList path .left = x ∧ emitList path .right = y ∧ event path
    then pathWeight u t w path else 0

def grid (m n : ℕ) : Finset Cell := (Finset.range (m + 1)).product (Finset.range (n + 1))

def W {J : Type*} [Fintype J] (w : Column A J → ℝ) (x y : List A)
    (i j : Cell) (mark : Column A J → Prop) : Matrix J J ℝ :=
  weights w (fun e => moves x.length y.length i j ∧
    output e = tokenAt x y i j ∧ mark e)

def recurrences {J : Type*} [Fintype J]
    (u t : J → ℝ) (w : Column A J → ℝ) (x y : List A)
    (C : Matrix J J ℝ) (F B : Cell → J → ℝ) : Prop :=
  ∀ c ∈ grid x.length y.length,
    F c = Matrix.vecMul ((if c = (0, 0) then u else 0) +
      ∑ p ∈ grid x.length y.length, Matrix.vecMul (F p) (W w x y p c (fun _ => True))) C ∧
    B c = Matrix.mulVec C ((if c = (x.length, y.length) then t else 0) +
      ∑ q ∈ grid x.length y.length, Matrix.mulVec (W w x y c q (fun _ => True)) (B q))

def gridEvent {J : Type*} [Fintype J] (w : Column A J → ℝ)
    (x y : List A) (F B : Cell → J → ℝ) (r : Side) (h : ℕ) (c : Status) : ℝ :=
  ∑ i ∈ grid x.length y.length, ∑ j ∈ grid x.length y.length,
    if tape r i + 1 = h ∧ tape r j = h then
      dotProduct (Matrix.vecMul (F i)
        (W w x y i j (fun e => status r e = some c))) (B j)
    else 0

def endpointLaw (p q : ℝ) (bothPresent : Bool) : ℝ :=
  if bothPresent then p * q else 1 - p * q

def endpointCensorPosterior (p q : ℝ) : ℝ := p * (1 - q) / (1 - p * q)
def endpointSource (p : ℝ) : Source Bool (Fin 3) where
  initial s := if s = 0 then 1 else 0
  stop s := if s = 2 then 1 else 0
  emit s t ab :=
    if s = 0 ∧ t = 1 ∧ ab = (some false, some false) then 1
    else if s = 1 ∧ t = 2 ∧ ab = (some true, some true) then p
    else if s = 1 ∧ t = 2 ∧ ab = (some true, none) then 1 - p
    else 0

def keepAll : Channel Bool Unit where
  initial _ := 1
  move _ _ _ keep := if keep then 1 else 0

def endpointChannel (q : ℝ) : Channel Bool (Fin 3) where
  initial s := if s = 0 then 1 else 0
  move s t _ keep :=
    if s = 0 ∧ t = 1 ∧ keep = true then 1
    else if s = 1 ∧ t = 2 then if keep then q else 1 - q
    else if s = 2 ∧ t = 2 ∧ keep = false then 1
    else 0
-- END SHARED DEFINITIONS

end TerminalObservation
