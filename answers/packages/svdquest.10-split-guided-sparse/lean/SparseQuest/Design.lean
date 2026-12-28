module
public import SparseQuest.Model

@[expose] public noncomputable section
namespace SparseQuest
open Finset

/-- Either predict the target or ask a question and branch on its reply. -/
inductive Plan (H Q B : Type*) where
  | guess (h : H)
  | ask (q : Q) (child : B → Plan H Q B)

variable {H Q B : Type*}

def Plan.correct (label : H → Q → B) (h : H) : Plan H Q B → Prop
  | .guess g => g = h
  | .ask q child => (child (label h q)).correct label h

def Plan.budget : ℕ → Plan H Q B → Prop
  | _, .guess _ => True
  | 0, .ask _ _ => False
  | d + 1, .ask _ child => ∀ b, (child b).budget d

def Solvable (label : H → Q → B) (S : Finset H) (d : ℕ) : Prop :=
  ∃ p : Plan H Q B, p.budget d ∧ ∀ h ∈ S, p.correct label h

def cell [DecidableEq B] (label : H → Q → B) (S : Finset H) (q : Q) (b : B) :=
  S.filter (fun h => label h q = b)

def survivors {α : Type*} [DecidableEq α] (F : Finset (Finset (Split α)))
    (qs : List (Query α)) : Finset (Finset (Split α)) := by
  classical
  exact F.filter (fun T => ∀ o ∈ qs, Displays T o)

/-- A missing reply spends one erasure. An arbitrary replacement spends one error. -/
def Plan.resilient (label : H → Q → B) (h : H) :
    ℕ → ℕ → Plan H Q (Option B) → Prop
  | _, _, .guess g => g = h
  | e, z, .ask q child =>
      Plan.resilient label h e z (child (some (label h q))) ∧
      (0 < e → ∀ b, Plan.resilient label h (e-1) z (child (some b))) ∧
      (0 < z → Plan.resilient label h e (z-1) (child none))

/-- Every branch asks the same questions in the same order. -/
def Plan.fixed : List Q → Plan H Q B → Prop
  | [], .guess _ => True
  | _ :: _, .guess _ | [], .ask _ _ => False
  | q :: qs, .ask a child => q = a ∧ ∀ b, Plan.fixed qs (child b)

/-- A fresh plan consumes its support on every branch, even after an erasure. -/
def Plan.fresh [DecidableEq Q] : Finset Q → Plan H Q B → Prop
  | _, .guess _ => True
  | S, .ask q child => q ∈ S ∧ ∀ b, Plan.fresh (S.erase q) (child b)

section Faults
variable {α : Type*} [DecidableEq α]

abbrev Reply (α : Type*) := Finset α × Option (Resolution α)

/-- Only the received labels contribute to the objective. -/
def labels (h : List (Reply α)) : List (Query α) :=
  h.filterMap fun o => o.2.map fun b => (o.1,b)

/-- Contradictions of a forced resolution. -/
def strikes (A : Split α) (h : List (Reply α)) : ℕ :=
  ((labels h).filter fun o => decide
    (restrictSplit A o.1 ≠ none ∧ restrictSplit A o.1 ≠ some o.2)).length

def live (X : Finset (Split α)) (e : ℕ) (h : List (Reply α)) :=
  X.filter fun A => strikes A h ≤ e

/-- A probe must use a fresh support that distinguishes two surviving splits. -/
def available (X : Finset (Split α)) (S : Finset (Finset α)) (e : ℕ)
    (h : List (Reply α)) (q : Finset α) : Prop :=
  q ∈ S ∧ q ∉ h.map Prod.fst ∧
    ∃ A ∈ live X e h, ∃ B ∈ live X e h, Witnesses q A B

/-- Reverse chronological transcript with a global strike counter per split. -/
inductive FaultTrace (X : Finset (Split α)) (S : Finset (Finset α)) (e : ℕ) :
    List (Reply α) → Prop
  | start : FaultTrace X S e []
  | next {h : List (Reply α)} {q : Finset α} (u : Option (Resolution α))
      (prior : FaultTrace X S e h) (ask : available X S e h q) :
      FaultTrace X S e ((q,u) :: h)
end Faults

end SparseQuest
