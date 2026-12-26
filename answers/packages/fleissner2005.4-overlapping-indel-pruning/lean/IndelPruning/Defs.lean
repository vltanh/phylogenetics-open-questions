import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace IndelPruning

open Classical
open scoped BigOperators

noncomputable section

abbrev Profile := ℕ → ℝ

def validProfile (d : Profile) : Prop :=
  d 0 = 0 ∧ (∀ k, 0 ≤ d k) ∧ Summable (fun k : ℕ => (k : ℝ) * d k)

def total (d : Profile) : ℝ :=
  ∑' j : ℕ, d (j + 1)

def excess (d : Profile) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * d (j + 1)

def tail (d : Profile) (k : ℕ) : ℝ :=
  ∑' j : ℕ, d (k + j)

def bothTail (d : Profile) (k : ℕ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * d (k + j)

def clipRate (d : Profile) (k : ℕ) (left right : Bool) : ℝ :=
  if left && right then bothTail d k
  else if left || right then tail d k else d k

def cutRate (d : Profile) (k : ℕ) (before after : ℕ) : ℝ :=
  clipRate d k (decide (before = 0)) (decide (after = 0))

def insideBirth (d : Profile) (ρ : ℝ) : ℝ :=
  ∑' j : ℕ, ρ ^ (j + 1) * d (j + 1)

def terminalBirth (d : Profile) (ρ : ℝ) : ℝ :=
  ∑' j : ℕ, ρ ^ (j + 1) * tail d (j + 1)

inductive Mode
  | full
  | left
  | right
  | inside

def leftEnd : Mode → Bool
  | .full | .left => true
  | _ => false

def rightEnd : Mode → Bool
  | .full | .right => true
  | _ => false

def insertionRate (d : Profile) (ρ : ℝ) (mode : Mode) (n k : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n+1), ρ ^ k *
    clipRate d k (leftEnd mode && decide (p = 0)) (rightEnd mode && decide (p = n))

def deletionRate (d : Profile) (mode : Mode) (n k : ℕ) : ℝ :=
  if k > n then 0 else
    ∑ p ∈ Finset.range (n-k+1),
      clipRate d k (leftEnd mode && decide (p = 0)) (rightEnd mode && decide (p+k = n))

def actualExit (d : Profile) (ρ : ℝ) (mode : Mode) (n : ℕ) : ℝ :=
  (∑' j : ℕ, insertionRate d ρ mode n (j+1)) +
    ∑ j ∈ Finset.range n, deletionRate d mode n (j+1)

def nonemptyFullExit (d : Profile) (ρ : ℝ) (n : ℕ) : ℝ :=
  (total d + insideBirth d ρ) * n + excess d + 2 * terminalBirth d ρ - insideBirth d ρ

def gapExit (d : Profile) (ρ : ℝ) (exterior : Bool) (n : ℕ) : ℝ :=
  (total d + insideBirth d ρ) * n +
    if exterior then terminalBirth d ρ else insideBirth d ρ

def geomMass (ρ : ℝ) (n : ℕ) : ℝ := (1-ρ) * ρ ^ n

def flux (d : Profile) (ρ : ℝ) (mode : Mode) (B : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (B+1), geomMass ρ n *
    (∑' j : ℕ, insertionRate d ρ mode n (B-n+1+j))

def fluxConstant (d : Profile) (mode : Mode) : ℝ :=
  match mode with
  | .full => total d + excess d
  | _ => total d

abbrev MarkedWord (α : Type) := List (Option α)

def relevant {α : Type} [DecidableEq α] (keep : Finset α)
    (w : MarkedWord α) : MarkedWord α :=
  w.map (fun mark => mark.filter (fun tag => decide (tag ∈ keep)))

def eraseInterval {α : Type} (w : List α) (p k : ℕ) : List α :=
  w.take p ++ w.drop (p+k)

def insertInterval {α : Type} (w v : List α) (p : ℕ) : List α :=
  w.take p ++ v ++ w.drop p

def joinOrigins {α : Type} [DecidableEq α] (f g : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ A ∈ S.powerset, f A * g (S \ A)

def poissonMass (x : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-x) * x ^ j / (Nat.factorial j : ℝ)

end
end IndelPruning
-- END SHARED DEFINITIONS
