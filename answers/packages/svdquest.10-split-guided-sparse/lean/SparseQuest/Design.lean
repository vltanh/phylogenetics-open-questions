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

end SparseQuest
