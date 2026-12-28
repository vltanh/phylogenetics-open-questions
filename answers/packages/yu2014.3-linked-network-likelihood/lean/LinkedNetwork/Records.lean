module

public import LinkedNetwork.Genome

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ}

abbrev Record (n : ℕ) := (Fin n → Fin n) × (Fin n → Bool) × Data n

def compact (S : State n) (i : Fin n) :=
  (univ.filter fun j => S.family j = S.family i).min' ⟨i,by simp⟩

def encode (S : State n) : Record n := (compact S,S.live,S.bases)

def decode (p : Fin n → Place) (q : Record n) : State n where
  family i := (q.1 i).val
  live := q.2.1
  bases := q.2.2
  place := p

def agree (S T : State n) :=
  S.place = T.place ∧ S.live = T.live ∧ S.bases = T.bases ∧
  ∀ i j, (S.family i = S.family j ↔ T.family i = T.family j)

def transition (D : Scheme n b) (p : Fin n → Place) (e : Event n b) (q : Record n) :=
  encode (event D (fun _ => True) e (decode p q))

def solve (D : Scheme n b) (p : Fin n → Place) (Y : Data n) (V : Record n → ℝ) :=
  draw (rate D) (transition D p) V = V ∧
  ∀ q, ¬unfinished (decode p q) → V q = observed Y (decode p q)

def table (D : Scheme n b) (p : Fin n → Place) (Y : Data n) : Record n → ℝ :=
  fun q => infinity D Y (decode p q)

def openTokens (q : Record n) := univ.filter fun i => q.2.1 i = true

def exactRootScore (m : ℕ) (P : Plan (State n)) (D : Scheme n b) (Y : Data n) :=
  approxPlan m P (infinity D Y)

end
end LinkedNetwork
