module

public import LinkedNetwork.Core

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

abbrev Site (b : ℕ) := Fin (b+1)
abbrev Letter := Fin 4
abbrev Data (n : ℕ) := Fin n → Letter
abbrev Place := ℕ × ℕ

structure State (n : ℕ) where
  live : Fin n → Bool
  family : Fin n → ℕ
  place : Fin n → Place
  bases : Data n

structure Scheme (n b : ℕ) where
  pos : Fin n → Site b
  gap : Fin b → ℝ
  refresh : ℝ
  valid : ∀ j, 0 ≤ gap j
  positive : 0 < refresh

variable {n b : ℕ}

def same (S : State n) (i j : Fin n) :=
  S.family j = S.family i ∧ S.place j = S.place i

def segment (D : Scheme n b) (S : State n) (i j : Fin n) :=
  same S i j ∧ D.pos j = D.pos i

def leader (S : State n) (i : Fin n) := ∀ j, same S i j → i ≤ j

def anchor (D : Scheme n b) (S : State n) (i : Fin n) :=
  ∀ j, segment D S i j → i ≤ j

def fuse (S : State n) (i j : Fin n) : State n :=
  { S with family := fun k => if same S j k then S.family i else S.family k }

def fresh (S : State n) := univ.sup S.family + 1

def cut (D : Scheme n b) (S : State n) (i : Fin n) (g : Fin b) : State n :=
  { S with family := fun k =>
      if same S i k ∧ g.castSucc < D.pos k then fresh S else S.family k }

def fill (D : Scheme n b) (S : State n) (i : Fin n) (a : Letter) : State n :=
  { S with
    live := fun k => if segment D S i k then false else S.live k
    bases := fun k => if S.live k ∧ segment D S i k then a else S.bases k }

abbrev Event (n b : ℕ) :=
  Unit ⊕ ((Fin n × Fin n) ⊕ ((Fin n × Fin b) ⊕ (Fin n × Letter)))

def rate (D : Scheme n b) : Event n b → ℝ
  | .inl _ => D.refresh
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (_,g))) => D.gap g
  | .inr (.inr (.inr _)) => D.refresh / 4

def clock (D : Scheme n b) := ∑ e, rate D e

def eligible (f : Place → Prop) (S : State n) (i j : Fin n) :=
  i < j ∧ leader S i ∧ leader S j ∧ f (S.place i) ∧ S.place j = S.place i

def mark (b : ℕ) (i : Fin n) (a : Letter) : Event n b := .inr (.inr (.inr (i,a)))

def event (D : Scheme n b) (f : Place → Prop) : Event n b → State n → State n
  | .inl _, S => S
  | .inr (.inl (i,j)), S => if eligible f S i j then fuse S i j else S
  | .inr (.inr (.inl (i,g))), S =>
    if leader S i ∧ f (S.place i) then cut D S i g else S
  | .inr (.inr (.inr (i,a))), S =>
    if anchor D S i ∧ f (S.place i) then fill D S i a else S

def jump (D : Scheme n b) (f : Place → Prop) : Op (State n) :=
  draw (rate D) (event D f)

def root (D : Scheme n b) := jump D (fun _ => True)

def hazard (D : Scheme n b) := D.refresh / clock D

def unfinished (S : State n) := ∃ i, S.live i = true

def pending (S : State n) : ℝ := if unfinished S then 1 else 0

def liveBit (i : Fin n) (S : State n) : ℝ := if S.live i then 1 else 0

def observed (Y : Data n) (S : State n) : ℝ := if S.bases = Y then 1 else 0

def lower (Y : Data n) (S : State n) : ℝ := if unfinished S then 0 else observed Y S

def infinity (D : Scheme n b) (Y : Data n) (S : State n) :=
  sSup (Set.range fun k => steps (root D) k (lower Y) S)

def residual (D : Scheme n b) (k : ℕ) := (n:ℝ) * (1-hazard D)^k

def gain (F : State n → ℝ) (S : State n) (q : Prop) (T : State n) : ℝ :=
  if q then F T - F S else 0

def generator (D : Scheme n b) (f : Place → Prop) (F : State n → ℝ) (S : State n) :=
  (∑ i, ∑ j, gain F S (eligible f S i j) (fuse S i j)) +
  (∑ i, ∑ g, D.gap g * gain F S (leader S i ∧ f (S.place i)) (cut D S i g)) +
  (∑ i, ∑ a : Letter, D.refresh/4 *
      gain F S (anchor D S i ∧ f (S.place i)) (fill D S i a))

end
end LinkedNetwork
