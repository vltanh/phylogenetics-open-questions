import Mathlib

/-! Canonical definitions copied verbatim into the independent Challenge.
The source optimality characterization of Moutet--Rivals--Pardi is an explicit
premise of the transfer theorems, never an axiom or a silently assumed result.
-/

-- BEGIN SHARED DEFINITIONS
namespace BoundaryCompression

inductive Kind where
  | zero | copy | choice
  deriving DecidableEq, Repr

/-- A half-open interval [lo,hi); empty intersections are allowed as values. -/
structure Span where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Span.inter (s t : Span) : Span := ⟨max s.lo t.lo, min s.hi t.hi⟩
def Span.nonempty (s : Span) : Prop := s.lo < s.hi
def Span.subset (s t : Span) : Prop := t.lo ≤ s.lo ∧ s.hi ≤ t.hi
instance (s : Span) : Decidable s.nonempty :=
  inferInstanceAs (Decidable (s.lo < s.hi))

instance (s t : Span) : Decidable (s.subset t) :=
  inferInstanceAs (Decidable (t.lo ≤ s.lo ∧ s.hi ≤ t.hi))

def Span.lift (f : ℕ → ℕ) (s : Span) : Span := ⟨f s.lo, f s.hi⟩

structure Gap where
  span : Span
  kind : Kind
  deriving DecidableEq, Repr

def Gap.lift (f : ℕ → ℕ) (g : Gap) : Gap := ⟨g.span.lift f, g.kind⟩

/-- The labels of MRP Rules R1.1--R1.6, using half-open gap endpoints. -/
def combineKind (g h : Gap) : Kind :=
  if g.span = h.span then
    if g.kind = .copy then (if h.kind = .copy then .copy else .choice)
    else if h.kind = .copy then .choice else .zero
  else if g.span.subset h.span then
    if g.kind = .copy then .copy else .choice
  else if h.span.subset g.span then
    if h.kind = .copy then .copy else .choice
  else .copy

def mergeGap (g h : Gap) : List Gap :=
  if (g.span.inter h.span).nonempty then
    [⟨g.span.inter h.span, combineKind g h⟩]
  else []

def mergeOne (g : Gap) : List Gap → List Gap
  | [] => []
  | h :: hs => mergeGap g h ++ mergeOne g hs

def mergeGaps : List Gap → List Gap → List Gap
  | [], _ => []
  | g :: gs, hs => mergeOne g hs ++ mergeGaps gs hs

inductive GapTree where
  | leaf (gaps : List Gap)
  | fork (left right : GapTree)

def GapTree.lift (f : ℕ → ℕ) : GapTree → GapTree
  | .leaf gs => .leaf (gs.map (Gap.lift f))
  | .fork l r => .fork (l.lift f) (r.lift f)

def bottomUp : GapTree → List Gap
  | .leaf gs => gs
  | .fork l r => mergeGaps (bottomUp l) (bottomUp r)

def inflate {A B V : Type*} (π : A → B) (f : B → V) : A → V :=
  fun a => f (π a)

def collapse {A B V : Type*} (σ : B → A) (f : A → V) : B → V :=
  fun b => f (σ b)

def FiberConstant {A B V : Type*} (π : A → B) (f : A → V) : Prop :=
  ∀ a a', π a = π a' → f a = f a'

/-- A single labelled gap constrains the whole interval, not each site separately. -/
def GapRule {B : Type*} (kind : Kind) (inside : B → Prop)
    (parent row : B → Bool) : Prop :=
  match kind with
  | .zero => ∀ b, inside b → row b = false
  | .copy => ∀ b, inside b → row b = parent b
  | .choice => (∀ b, inside b → row b = false) ∨
      (∀ b, inside b → row b = parent b)

def RowRule {B G : Type*} (inside : G → B → Prop) (kind : G → Kind)
    (parent row : B → Bool) : Prop :=
  (∀ b, (∀ g, ¬inside g b) → row b = true) ∧
  ∀ g, GapRule (kind g) (inside g) parent row

/-- A ranked parent map; finite rooted trees are the intended application. -/
structure NodeOrder (N : Type*) where
  root : N
  parent : N → N
  rank : N → ℕ
  parent_lt : ∀ v, v ≠ root → rank (parent v) < rank v

def Generated {N B G : Type*} (O : NodeOrder N)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → B → Bool) : Prop :=
  (∀ b, H O.root b = true) ∧
  ∀ v, v ≠ O.root → RowRule (inside v) (kind v) (H (O.parent v)) (H v)

def inflateHistory {N A B : Type*} (π : A → B)
    (H : N → B → Bool) : N → A → Bool := fun v => inflate π (H v)

def collapseHistory {N A B : Type*} (σ : B → A)
    (H : N → A → Bool) : N → B → Bool := fun v => collapse σ (H v)

def pullInside {N A B G : Type*} (π : A → B)
    (inside : N → G → B → Prop) : N → G → A → Prop :=
  fun v g a => inside v g (π a)

/-- skip = parent absent, keep = both present, lose = parent present/child absent. -/
inductive Event where
  | skip | keep | lose
  deriving DecidableEq, Repr

def step (s : Bool × ℕ) (e : Event) : Bool × ℕ :=
  match e with
  | .skip => s
  | .keep => (false, s.2)
  | .lose => (true, s.2 + if s.1 then 0 else 1)

def scan (s : Bool × ℕ) (xs : List Event) : Bool × ℕ := xs.foldl step s
def events (xs : List Event) : ℕ := (scan (false, 0) xs).2

def stutter : List (Event × ℕ) → List Event
  | [] => []
  | (e, n) :: xs => List.replicate n e ++ stutter xs

def PositiveWidths (xs : List (Event × ℕ)) : Prop := ∀ x ∈ xs, 0 < x.2

end BoundaryCompression
-- END SHARED DEFINITIONS
