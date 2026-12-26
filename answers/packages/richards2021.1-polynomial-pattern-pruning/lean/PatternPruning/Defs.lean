import Mathlib

set_option autoImplicit false

namespace PatternPruning

structure Counts where
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq, Repr

def degree (s : Counts) : ℕ := s.one + s.two + s.three

def emptyCounts : Counts := ⟨0, 0, 0⟩

def plusCounts (s t : Counts) : Counts :=
  ⟨s.one + t.one, s.two + t.two, s.three + t.three⟩

def chargeCounts (g : Fin 4) : Counts :=
  ⟨if g = 1 then 1 else 0, if g = 2 then 1 else 0, if g = 3 then 1 else 0⟩

/-- All six actual unordered nonzero-charge merger types, including zero weights. -/
def rawMoves (s : Counts) : Fin 6 → ℕ × Counts :=
  ![(s.one.choose 2, ⟨s.one - 2, s.two, s.three⟩),
    (s.two.choose 2, ⟨s.one, s.two - 2, s.three⟩),
    (s.three.choose 2, ⟨s.one, s.two, s.three - 2⟩),
    (s.one * s.two, ⟨s.one - 1, s.two - 1, s.three + 1⟩),
    (s.one * s.three, ⟨s.one - 1, s.two + 1, s.three - 1⟩),
    (s.two * s.three, ⟨s.one + 1, s.two - 1, s.three - 1⟩)]

/-- Finite valid count states; the enclosing cube makes finiteness explicit. -/
abbrev State (n : ℕ) :=
  {s : Fin (n+1) × Fin (n+1) × Fin (n+1) //
    s.1.val + s.2.1.val + s.2.2.val ≤ n}

def counts {n : ℕ} (s : State n) : Counts := ⟨s.val.1, s.val.2.1, s.val.2.2⟩

def grade {n : ℕ} (s : State n) : ℕ := degree (counts s)

def ofCounts (n : ℕ) (s : Counts) (h : degree s ≤ n) : State n :=
  ⟨(⟨s.one, by dsimp [degree] at h; omega⟩,
    ⟨s.two, by dsimp [degree] at h; omega⟩,
    ⟨s.three, by dsimp [degree] at h; omega⟩), h⟩

def lambda (c r : ℝ) (k : ℕ) : ℝ := c * (k.choose 2 : ℝ) + r * k

/-- Rows index source count states, columns destination states. -/
noncomputable def generator (n : ℕ) (c r : ℝ) : Matrix (State n) (State n) ℝ :=
  fun s t => (∑ a : Fin 6,
    if (rawMoves (counts s) a).2 = counts t then
      c * ((rawMoves (counts s) a).1 : ℝ) else 0) -
    if s = t then lambda c r (grade s) else 0

abbrev Vec (n : ℕ) := State n → ℝ

noncomputable def evolve (n : ℕ) (c r t : ℝ) : Vec n →ₗ[ℝ] Vec n :=
  Matrix.vecMulLinear (NormedSpace.exp (t • generator n c r))

/-- Coefficients multiply by ordinary convolution; inputs of total degree at
most n never lose any term to the enclosing finite state space. -/
noncomputable def convolve (n : ℕ) (u v : Vec n) : Vec n :=
  fun z => ∑ s : State n, ∑ t : State n,
    if plusCounts (counts s) (counts t) = counts z then u s * v t else 0

def walsh : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

noncomputable def basisCharge (n : ℕ) (g : Fin 4) : Vec n :=
  fun s => if counts s = chargeCounts g then 1 else 0

noncomputable def observation (n : ℕ) (x : Fin 4) : Vec n :=
  ∑ g : Fin 4, (walsh g x / 4) • basisCharge n g

/-- Finite first-event recurrence above the species-tree root. -/
noncomputable def rootMoment (c r : ℝ) : ℕ → Counts → ℝ
  | 0, s => if degree s = 0 then 1 else 0
  | fuel+1, s => if degree s = 0 then 1 else
      (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
        rootMoment c r fuel (rawMoves s a).2) / lambda c r (degree s)

noncomputable def rootEvaluation (n : ℕ) (c r : ℝ) (v : Vec n) : ℝ :=
  ∑ s : State n, v s * rootMoment c r n (counts s)

/-- Unary population edges and binary species divergences, with leaf observations. -/
inductive Tree where
  | leaf (x : Fin 4)
  | fork (left right : Tree)
  | edge (c r duration : ℝ) (child : Tree)

def leafCount : Tree → ℕ
  | .leaf _ => 1
  | .fork l r => leafCount l + leafCount r
  | .edge _ _ _ child => leafCount child

noncomputable def prune (n : ℕ) : Tree → Vec n
  | .leaf x => observation n x
  | .fork l r => convolve n (prune n l) (prune n r)
  | .edge c r t child => evolve n c r t (prune n child)

end PatternPruning
