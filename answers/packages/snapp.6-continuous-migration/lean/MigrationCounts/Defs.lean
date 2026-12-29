module

public import Mathlib

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

abbrev Tag (D : Type*) := D × Bool
abbrev Counts (D : Type*) := Tag D → ℕ
abbrev Payoff (D : Type*) := Counts D → ℝ
abbrev Labels (D L : Type*) := L → Option (Tag D)

variable {D L : Type*}

def other (i : Tag D) : Tag D := (i.1, !i.2)

structure Rates (D : Type*) where
  reset : Tag D → ℝ
  coal : D → ℝ
  jump : D → D → ℝ
  reset_nn : ∀ i, 0 ≤ reset i
  coal_nn : ∀ d, 0 ≤ coal d
  jump_nn : ∀ u v, 0 ≤ jump u v
  diagonal : ∀ d, jump d d = 0

def size [Fintype D] (x : Counts D) := ∑ i, x i

def lose [DecidableEq D] (x : Counts D) (i : Tag D) : Counts D :=
  fun j => if j = i then x j - 1 else x j

def gain [DecidableEq D] (x : Counts D) (i : Tag D) : Counts D :=
  fun j => if j = i then x j + 1 else x j

def move [DecidableEq D] (x : Counts D) (i : Tag D) (d : D) :=
  gain (lose x i) (d,i.2)

def bucket [DecidableEq D] [Fintype L] (z : Labels D L) (i : Tag D) :=
  univ.filter fun l => z l = some i

def compress [DecidableEq D] [Fintype L] (z : Labels D L) : Counts D :=
  fun i => (bucket z i).card

/-- Rate per active requirement of a compatible reset or a like-coloured merger. -/
def release (R : Rates D) (x : Counts D) (i : Tag D) : ℝ :=
  R.reset i + R.coal i.1 / 2 * ((x i - 1 : ℕ) : ℝ)

def killed (R : Rates D) (x : Counts D) (i : Tag D) : ℝ :=
  R.reset (other i) + R.coal i.1 / 2 * x (other i)

variable [Fintype D]

def rowRate (R : Rates D) (x : Counts D) (i : Tag D) : ℝ :=
  release R x i + killed R x i + ∑ d, R.jump i.1 d

def intensity (R : Rates D) (x : Counts D) : ℝ :=
  ∑ i, (x i : ℝ) * rowRate R x i

structure Clock (R : Rates D) (n : ℕ) where
  rate : ℝ
  positive : 0 < rate
  cap : ∀ x, size x ≤ n → intensity R x ≤ rate

def RangeAt (n : ℕ) (f : Payoff D) := ∀ x, size x ≤ n → 0 ≤ f x ∧ f x ≤ 1

def CloseAt (n : ℕ) (f g : Payoff D) (ε : ℝ) :=
  ∀ x, size x ≤ n → |f x - g x| ≤ ε

def FloorRate (R : Rates D) (ρ : ℝ) :=
  0 < ρ ∧ ∀ i, ρ ≤ R.reset i + R.reset (other i)

variable [DecidableEq D]

def proposals (R : Rates D) (x : Counts D) (i : Tag D) (f : Payoff D) : ℝ :=
  release R x i * f (lose x i) + ∑ d, R.jump i.1 d * f (move x i d)

def step (R : Rates D) (c : ℝ) (f : Payoff D) (x : Counts D) : ℝ :=
  ((c - intensity R x) * f x + ∑ i, (x i : ℝ) * proposals R x i f) / c

def active (x : Counts D) : ℝ := size x

def terminal (x : Counts D) : ℝ := if size x = 0 then 1 else 0

def chain (R : Rates D) (c : ℝ) (k : ℕ) (f : Payoff D) :=
  (step R c)^[k] f

def wt (q : ℝ) (k : ℕ) : ℝ := q ^ k / (k.factorial : ℝ)

def blend (q : ℝ) (a : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, wt q k * a k) / Real.exp q

def epoch (R : Rates D) (c t : ℝ) (f : Payoff D) (x : Counts D) : ℝ :=
  blend (c*t) fun k => chain R c k f x

def stationary (R : Rates D) (c : ℝ) (x : Counts D) : ℝ :=
  Filter.limUnder Filter.atTop fun k => chain R c k terminal x

variable [Fintype L] [DecidableEq L]

def labelRate (R : Rates D) (z : Labels D L) : ℝ :=
  ∑ i, ∑ l ∈ bucket z i,
    (R.reset i + R.reset (other i) +
    (∑ _ ∈ (bucket z i).erase l, R.coal i.1 / 2) +
    (∑ _ ∈ bucket z (other i), R.coal i.1 / 2) + ∑ d, R.jump i.1 d)

def labelStep (R : Rates D) (c : ℝ) (f : Labels D L → ℝ) (z : Labels D L) :=
  ((c - labelRate R z) * f z +
  ∑ i, ∑ l ∈ bucket z i,
    ((R.reset i * f (Function.update z l none) +
     ∑ _ ∈ (bucket z i).erase l, R.coal i.1 / 2 * f (Function.update z l none)) +
     ∑ d, R.jump i.1 d * f (Function.update z l (some (d,i.2))))) / c

def labelEpoch (R : Rates D) (c t : ℝ) (f : Labels D L → ℝ) (z : Labels D L) :=
  blend (c*t) fun k => (labelStep R c)^[k] f z

end MigrationCounts
