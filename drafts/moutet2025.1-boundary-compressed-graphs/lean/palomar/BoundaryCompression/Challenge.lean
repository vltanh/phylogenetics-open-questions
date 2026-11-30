import Mathlib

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

namespace BoundaryCompressionChallenge

open BoundaryCompression
open scoped BigOperators

theorem span_inter_lift (f : ℕ → ℕ) (hf : StrictMono f) (s t : Span) :
    (s.inter t).lift f = (s.lift f).inter (t.lift f) := by
  sorry

theorem mergeGap_lift (f : ℕ → ℕ) (hf : StrictMono f) (g h : Gap) :
    mergeGap (g.lift f) (h.lift f) = (mergeGap g h).map (Gap.lift f) := by
  sorry

theorem bottomUp_lift (f : ℕ → ℕ) (hf : StrictMono f) (T : GapTree) :
    bottomUp (T.lift f) = (bottomUp T).map (Gap.lift f) := by
  sorry

theorem rowRule_inflate_iff {A B G : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (inside : G → B → Prop) (kind : G → Kind)
    (parent row : B → Bool) :
    RowRule (fun g a => inside g (π a)) kind (inflate π parent) (inflate π row) ↔
      RowRule inside kind parent row := by
  sorry

theorem rowRule_fiberConstant {A B G : Type*} (π : A → B)
    (inside : G → B → Prop) (kind : G → Kind) (parent row : A → Bool)
    (hp : FiberConstant π parent)
    (h : RowRule (fun g a => inside g (π a)) kind parent row) :
    FiberConstant π row := by
  sorry

theorem generated_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind) (H : N → B → Bool) :
    Generated O (pullInside π inside) kind (inflateHistory π H) ↔
      Generated O inside kind H := by
  sorry

theorem generated_fiberConstant {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∀ v, FiberConstant π (H v) := by
  sorry

theorem generated_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∃! K, Generated O inside kind K ∧ inflateHistory π K = H := by
  sorry

theorem optimum_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (K : N → B → Bool) :
    rawOptimal (inflateHistory π K) ↔ blockOptimal K := by
  sorry

theorem optimum_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (H : N → A → Bool) (hH : rawOptimal H) :
    ∃! K, blockOptimal K ∧ inflateHistory π K = H := by
  sorry

theorem marginal_graph_transfer {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (v : N) (paths : (B → Bool) → Prop)
    (graphSpec : ∀ r, paths r ↔ ∃ K, blockOptimal K ∧ K v = r)
    (row : A → Bool) :
    (∃ H, rawOptimal H ∧ H v = row) ↔ ∃ r, paths r ∧ inflate π r = row := by
  sorry

theorem step_idempotent (s : Bool × ℕ) (e : Event) :
    step (step s e) e = step s e := by
  sorry

theorem scan_stutter (s : Bool × ℕ) (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    scan s (stutter xs) = scan s (xs.map Prod.fst) := by
  sorry

theorem events_stutter (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    events (stutter xs) = events (xs.map Prod.fst) := by
  sorry

theorem deletion_cost_stutter {E : Type*} [DecidableEq E] (edges : Finset E)
    (words : E → List (Event × ℕ))
    (h : ∀ e ∈ edges, PositiveWidths (words e)) :
    (∑ e ∈ edges, events (stutter (words e))) =
      ∑ e ∈ edges, events ((words e).map Prod.fst) := by
  sorry

theorem vertex_storage_bound (n b q : ℕ) (hq : q ≤ b + 1) :
    n * (q + 2) ≤ n * (b + 3) := by
  sorry

end BoundaryCompressionChallenge
