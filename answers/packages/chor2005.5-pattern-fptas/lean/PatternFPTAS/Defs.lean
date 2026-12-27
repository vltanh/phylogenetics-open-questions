import Mathlib

/-!
Actual finite-state symmetric pruning, branch grids, geometric buckets, and the
witness-retaining dynamic program. No likelihood approximation is assumed in a definition.
-/
noncomputable section
open scoped BigOperators
namespace PatternFPTAS

abbrev Message (k r : ℕ) := Fin k → Fin r → ℝ

inductive Tree (k r : ℕ) where
  | leaf (observed : Fin k → Fin r)
  | fork (left right : Tree k r)

def edges : Tree k r → ℕ
  | .leaf _ => 0
  | .fork l r => edges l + edges r + 2

def forks : Tree k r → ℕ
  | .leaf _ => 0
  | .fork l r => forks l + forks r + 1

def Cfg : Tree k r → Type
  | .leaf _ => Unit
  | .fork l r => ℝ × Cfg l × ℝ × Cfg r

def zeroCfg : (t : Tree k r) → Cfg t
  | .leaf _ => ()
  | .fork l r => (0, zeroCfg l, 0, zeroCfg r)

def admissible : (t : Tree k r) → Cfg t → Prop
  | .leaf _, _ => True
  | .fork l r, (u,p,v,q) => 0 ≤ u ∧ u ≤ 1 ∧ admissible l p ∧
      0 ≤ v ∧ v ≤ 1 ∧ admissible r q

/-- Noise parameter u=1-exp(-t), with arbitrary nonnegative branch length,
including the compactified endpoint u=1. CFN flip probability is u/2. -/
def kernel (r : ℕ) (u : ℝ) (a b : Fin r) : ℝ :=
  (if a = b then 1-u else 0) + u / r

def step (u : ℝ) (x : Message k r) : Message k r :=
  fun j a => ∑ b, kernel r u a b * x j b

def merge (u : ℝ) (x : Message k r) (v : ℝ) (y : Message k r) : Message k r :=
  fun j a => step u x j a * step v y j a

def prune : (t : Tree k r) → Cfg t → Message k r
  | .leaf x, _ => fun j a => if a = x j then 1 else 0
  | .fork l r, (u,p,v,q) => merge u (prune l p) v (prune r q)

def site (t : Tree k r) (p : Cfg t) (j : Fin k) : ℝ :=
  (∑ a, prune t p j a) / r

def mass (c : Fin k → ℕ) : ℕ := ∑ j, c j

/-- Used only on positive site probabilities; zero-probability competitors have
infinite negative log likelihood and are explicitly excluded from finite comparisons. -/
def loss (t : Tree k r) (c : Fin k → ℕ) (p : Cfg t) : ℝ :=
  ∑ j, (c j : ℝ) * (-Real.log (site t p j))

def positive (t : Tree k r) (p : Cfg t) : Prop := ∀ j, 0 < site t p j

def eta (H : ℕ) : ℝ := 1 / H

def base (H : ℕ) : ℝ := 1 / (1 + eta H)

def smooth (H : ℕ) (u : ℝ) : ℝ := eta H + (1-eta H)*u

def roundEdge (H : ℕ) (u : ℝ) : ℝ :=
  (⌊(H : ℝ)^2 * smooth H u⌋₊ : ℝ) / (H : ℝ)^2

def edgeGrid (H : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Icc H (H^2)).image (fun z : ℕ => (z : ℝ)/(H : ℝ)^2)

def onGrid (H : ℕ) : (t : Tree k r) → Cfg t → Prop
  | .leaf _, _ => True
  | .fork l r, (u,p,v,q) => u ∈ edgeGrid H ∧ onGrid H l p ∧
      v ∈ edgeGrid H ∧ onGrid H r q

def rounded (H : ℕ) : (t : Tree k r) → Cfg t → Cfg t
  | .leaf _, _ => ()
  | .fork l r, (u,p,v,q) => (roundEdge H u, rounded H l p,
      roundEdge H v, rounded H r q)

/-- The least geometric lower endpoint. B+1 is reserved for values outside the
finite positive range; it is never used by feasible internal messages. -/
def bucket (B : ℕ) (a x : ℝ) : ℕ :=
  if h : ∃ z : ℕ, z ≤ B ∧ a^z ≤ x then Nat.find h else B+1

def binDepth (r H E : ℕ) : ℕ := (E+1)*H*(Nat.log 2 (r*H)+1)

def msgKey (H B : ℕ) (x : Message k r) : Fin k → Fin r → Fin (B+2) :=
  fun j a => ⟨bucket B (base H) (x j a), by
    unfold bucket
    split_ifs with h
    · exact lt_of_le_of_lt (Nat.find_spec h).1 (by omega)
    · omega⟩

/-- Select one actual input object for each occupied key. -/
def trim {β γ : Type} (key : β → γ) (s : Finset β) : Finset β := by
  classical
  exact (s.image key).attach.image (fun z => Classical.choose (Finset.mem_image.mp z.property))

def raw (H : ℕ) {l r : Tree k q} (L : Finset (Cfg l)) (R : Finset (Cfg r)) :
    Finset (Cfg (.fork l r)) := by
  classical
  exact ((edgeGrid H ×ˢ L) ×ˢ (edgeGrid H ×ˢ R)).image
    (fun z => (z.1.1,z.1.2,z.2.1,z.2.2))

def table (H B : ℕ) : (t : Tree k r) → Finset (Cfg t)
  | .leaf _ => by classical exact {()}
  | .fork l r => trim (fun p => msgKey H B (prune (.fork l r) p))
      (raw H (table H B l) (table H B r))

def score (H B : ℕ) (t : Tree k r) (c : Fin k → ℕ) (p : Cfg t) : ℕ :=
  ∑ j, c j * bucket B (base H) (site t p j)

/-- Finite minimization uses only the integer bin score, including for
binary-encoded multiplicities. It never raises a rational to a huge site count. -/
def winner (H B : ℕ) (t : Tree k r) (c : Fin k → ℕ) : Cfg t := by
  classical
  let s := table H B t
  by_cases h : s.Nonempty
  · let z := (s.image (score H B t c)).min' (h.image _)
    have hz : ∃ p ∈ s, score H B t c p = z :=
      Finset.mem_image.mp (Finset.min'_mem _ _)
    exact Classical.choose hz
  · exact zeroCfg t

def dominates (d : ℝ) (x y : Message k r) : Prop :=
  ∀ j a, d * y j a ≤ x j a

end PatternFPTAS
