import Mathlib.Data.Real.Basic

namespace PaparaErasure

/-- `true` represents A; `false` represents any one fixed other base, such as C. -/
abbrev Word := List Bool

inductive Step where
  | keep (base : Bool)
  | discard (base : Bool)
  | gap
  deriving DecidableEq, Repr

abbrev Trace := List Step

def countBase (base : Bool) : Word → ℕ
  | [] => 0
  | b :: q => (if b = base then 1 else 0) + countBase base q

def query : Trace → Word
  | [] => []
  | Step.keep b :: t => b :: query t
  | Step.discard b :: t => b :: query t
  | Step.gap :: t => query t

def kept (base : Bool) : Trace → ℕ
  | [] => 0
  | Step.keep b :: t => (if b = base then 1 else 0) + kept base t
  | _ :: t => kept base t

def discarded (base : Bool) : Trace → ℕ
  | [] => 0
  | Step.discard b :: t => (if b = base then 1 else 0) + discarded base t
  | _ :: t => discarded base t

def gaps : Trace → ℕ
  | [] => 0
  | Step.gap :: t => 1 + gaps t
  | _ :: t => gaps t

/-- Each internal reference-gap run pays 2 for its first base and 1 thereafter. -/
def gapRuns (previousGap : Bool) : Trace → ℕ
  | [] => 0
  | Step.gap :: t => (if previousGap then 0 else 1) + gapRuns true t
  | _ :: t => gapRuns false t

def gapCharge (t : Trace) : ℕ := gaps t + gapRuns false t

def span (t : Trace) : ℕ := kept true t + kept false t + gaps t

/-- Reference prefix/suffix overhangs are implicit and free. -/
def Valid (q : Word) (m : ℕ) (t : Trace) : Prop := query t = q ∧ span t ≤ m

def cost (mismatch insertion : ℝ) (t : Trace) : ℝ :=
  mismatch * kept false t + insertion * (discarded true t + discarded false t) + gapCharge t

def PrimaryOptimal (q : Word) (m : ℕ) (mismatch insertion : ℝ) (t : Trace) : Prop :=
  Valid q m t ∧ ∀ u, Valid q m u → cost mismatch insertion t ≤ cost mismatch insertion u

/-- Retain the first `a` A bases and the first `b` non-A bases. -/
def select : Word → ℕ → ℕ → Trace
  | [], _, _ => []
  | true :: q, 0, b => Step.discard true :: select q 0 b
  | true :: q, a + 1, b => Step.keep true :: select q a b
  | false :: q, a, 0 => Step.discard false :: select q a 0
  | false :: q, a, b + 1 => Step.keep false :: select q a b

def goodCapacity (q : Word) (m : ℕ) := min (countBase true q) m

def badCapacity (q : Word) (m : ℕ) :=
  min (countBase false q) (m - goodCapacity q m)

def erasedTrace (q : Word) (m : ℕ) := select q (goodCapacity q m) 0

def fullTrace (q : Word) (m : ℕ) := select q (goodCapacity q m) (badCapacity q m)

/-- Placement/reference likelihood ratio in the repeated-reference-pattern family. -/
def retainedLikelihood (pA pC : ℝ) (t : Trace) : ℝ :=
  pA ^ kept true t * pC ^ kept false t

/-- Add null-model factors for every discarded, still-observed query base. -/
def fullLikelihood (pA pC nullA nullC : ℝ) (t : Trace) : ℝ :=
  retainedLikelihood pA pC t * nullA ^ discarded true t * nullC ^ discarded false t

/-- A JC pruning message is `(weight(A), weight(C))`; G,T have the C weight. -/
abbrev Message := ℝ × ℝ

noncomputable def jcStep (x : ℝ) (v : Message) : Message :=
  (((1 + 3*x) * v.1 + 3*(1-x) * v.2) / 4,
   ((1-x) * v.1 + (3+x) * v.2) / 4)

def joinMsg (u v : Message) : Message := (u.1*v.1, u.2*v.2)

inductive JCExpr where
  | leaf
  | edge (x : ℝ) (nonneg : 0 ≤ x) (atMostOne : x ≤ 1) (child : JCExpr)
  | join (left right : JCExpr)

noncomputable def message : JCExpr → Message
  | .leaf => (1, 0)
  | .edge x _ _ child => jcStep x (message child)
  | .join left right => joinMsg (message left) (message right)

def MessageValid (v : Message) : Prop := 0 < v.1 ∧ 0 ≤ v.2 ∧ v.2 ≤ v.1

noncomputable def probA (v : Message) : ℝ := v.1 / (v.1 + 3*v.2)
noncomputable def probC (v : Message) : ℝ := v.2 / (v.1 + 3*v.2)

end PaparaErasure
