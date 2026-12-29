module

public import LinkedNetwork.Network

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ}

def proposalList (D : Scheme n b) (f : Place → Prop) (A : List (Event n b)) (S : State n) :=
  A.foldl (fun T e => event D f e T) S

structure Script (n b v : ℕ) where
  side : Fin v → Fin n → Bool
  proposals : Fin v → Vertex v → List (Event n b)

def carry (D : Scheme n b) (W : Script n b v) (S : State n) : Action n v → State n
  | .travel i p => proposalList D (fun a => a = (i.val,p.val)) (W.proposals i p) S
  | .route i p q j => board i (if W.side i j then p else q) j S
  | .shift a c => relocate a c S

def trace (N : Network n v) (D : Scheme n b) (W : Script n b v) :=
  (schedule N).foldl (carry D W) (start N)

def waiting (v j : ℕ) (S : State n) := separate S ∧
  ∀ a, ∃ p : Vertex v, j ≤ p.val ∧ S.place a = stop p.val

def proposalMark (D : Scheme n b) (f : Place → Prop) (S : State n)
    (e : Event n b) (i : Fin n) : Option Letter :=
  match e with
  | .inr (.inr (.inr (j,a))) =>
    if anchor D S j ∧ f (S.place j) ∧ segment D S j i then some a else none
  | _ => none

def firstMark (D : Scheme n b) (f : Place → Prop) (i : Fin n) :
    List (Event n b) → State n → Option Letter
  | [], _ => none
  | e::A, S => (proposalMark D f S e i).or (firstMark D f i A (event D f e S))

def jc (x : ℝ) (a c : Letter) :=
  (if a = c then Real.exp (-x) else 0) + (1-Real.exp (-x))/4

def discrete (h : ℝ) (k : ℕ) (a c : Letter) :=
  (if a = c then (1-h)^k else 0) + (1-(1-h)^k)/4

end
end LinkedNetwork
