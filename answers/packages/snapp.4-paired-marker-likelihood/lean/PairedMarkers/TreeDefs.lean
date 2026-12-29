module

public import PairedMarkers.KernelDefs
public import PairedMarkers.PathDefs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

abbrev State (n d : ℕ) := Box (Segment d) n

/-- Compatible ordered assignments to sampled chromosomes. Distinct phases
may share a histogram. -/
structure Tip (n d : ℕ) where
  size : ℕ
  assignment : Fin size → List (Segment d)
  state : Fin size → State n d
  represents : ∀ i, multisetOf (state i) = hist (assignment i)

structure Edge (d : ℕ) where
  rates : BlockRates d
  time : ℝ

inductive Population (n d : ℕ) where
  | sample (data : Tip n d)
  | join (L : Population n d) (l : Edge d) (R : Population n d) (r : Edge d)

variable {d n : ℕ}

def Edge.Valid (B : BlockRates d) (e : Edge d) : Prop :=
  e.rates.Valid ∧ 0 ≤ e.time ∧ e.rates.weight = B.weight

def edgeAction (n : ℕ) (e : Edge d) : Matrix (State n d) (State n d) ℝ :=
  propagator n (block e.rates) e.time

def SumsTo (x y z : State n d) : Prop := ∀ k, multisetOf x k + multisetOf y k = multisetOf z k

def prune (B : BlockRates d) : Population n d → State n d → ℝ
  | .sample data, z => ∑ i, if data.state i = z then frontier B (data.assignment i) else 0
  | .join L l R r, z => by
    classical
    exact ∑ a, ∑ b, if SumsTo a b z then
      (∑ i, prune B L i * edgeAction n l i a) *
      (∑ j, prune B R j * edgeAction n r j b) else 0

/-- Sum every choice of leaf assignments, lower and upper branch endpoints
and resulting join states. The continuation scores the state at the root. -/
def enumerate (B : BlockRates d) : Population n d → (State n d → ℝ) → ℝ
  | .sample data, h => ∑ i, frontier B (data.assignment i) * h (data.state i)
  | .join L l R r, h => by
    classical
    exact enumerate B L fun i => enumerate B R fun j =>
      ∑ a, ∑ b, ∑ z, if SumsTo a b z then edgeAction n l i a * edgeAction n r j b * h z else 0

def extendRoot (B : BlockRates d) (seen : Fin d → Bool)
    (h : Legal n (block B) seen → ℝ) (x : State n d) : ℝ := by
  classical
  exact if ok : Allowed (block B) seen x then h ⟨x,ok⟩ else 0

def joint (B : BlockRates d) (seen : Fin d → Bool)
    (T : Population n d) (h : Legal n (block B) seen → ℝ) : ℝ := by
  letI := Fintype.ofFinite (Legal n (block B) seen)
  exact ∑ x, prune B T x.val * h x

end PairedMarkers
