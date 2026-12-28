module

public import LinkedNetwork.Network

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ}

def enclosed (l x u : Settings n b v) :=
  l.dna.pos = x.dna.pos ∧
  (∀ e, rate l.dna e ≤ rate x.dna e ∧ rate x.dna e ≤ rate u.dna e) ∧
  (∀ i p, l.time i p ≤ x.time i p ∧ x.time i p ≤ u.time i p) ∧
  (∀ i, l.gamma i ≤ x.gamma i ∧ x.gamma i ≤ u.gamma i)

def drift (l u : Settings n b v) := 1 - clock l.dna / clock u.dna

def variation (l u : Settings n b v) (m : ℕ) : Action n v → ℝ
  | .shift _ _ => 0
  | .route i _ _ _ => u.gamma i - l.gamma i
  | .travel i p => (mean u i p - mean l i p) + m * drift l u

def effect (N : Network n v) (l u : Settings n b v) (m k : ℕ) :=
  ((schedule N).map (variation l u m)).sum + k * drift l u

def allowance (N : Network n v) (l u : Settings n b v) (m k : ℕ) :=
  budget m (plan N u) + n * (1-l.dna.refresh / clock u.dna)^k + effect N l u m k

structure Box (n : ℕ) where
  b : ℕ
  v : ℕ
  N : Network n v
  l : Settings n b v
  u : Settings n b v
  sorted : enclosed l l u

def Box.point (B : Box n) : Candidate n := ⟨B.b,B.v,B.N,B.l⟩

def Box.contains (B : Box n) (c : Candidate n) :=
  ∃ x, enclosed B.l x B.u ∧ c = ⟨B.b,B.v,B.N,x⟩

def Box.estimate (Y : Data n) (m k : ℕ) (B : Box n) := score B.N B.l Y m k

def Box.width (m k : ℕ) (B : Box n) := allowance B.N B.l B.u m k

end
end LinkedNetwork
