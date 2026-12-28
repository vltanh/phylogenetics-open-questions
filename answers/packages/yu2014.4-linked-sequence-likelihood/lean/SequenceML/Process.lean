module

public import SequenceML.Core

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


structure Clock where
  D : ℕ
  mu : ℕ
  pos : 0 < D

def Clock.speed (c : Clock) : ℝ := c.mu / (c.D:ℝ)

def spent (r : Alignment n s) (F : Forest n) := (F.map (degree r)).sum

def mergeHead (a : Block n) : Forest n → List (Forest n)
  | [] => []
  | b :: F => ((a+b) :: F) :: (mergeHead a F).map (b :: ·)

def mergers : Forest n → List (Forest n)
  | [] => []
  | b :: F => mergeHead b F ++ (mergers F).map (b :: ·)

def count (F : Forest n) := F.length.choose 2

def hazard (c : Clock) (r : Alignment n s) (F : Forest n) : ℕ :=
  c.D * count F + c.mu * spent r F

def segment (c : Clock) (F : Forest n) (t : ℝ) (tr : Trace n) : Trace n :=
  F.map (fun b => (b, c.speed*t)) ++ tr

def survival (F : Forest n) (t : ℝ) : ℝ := Real.exp (-(count F : ℝ)*t)

def stopEdge (c : Clock) (V : Forest n → Trace n → ℝ) (F : Forest n) (t : ℝ)
    (tr : Trace n) : ℝ := survival F t * V F (segment c F t tr)

def finiteEdge (c : Clock) (V : Forest n → Trace n → ℝ) :
    ℕ → Forest n → ℝ → Trace n → ℝ
  | 0, F, t, tr => stopEdge c V F t tr
  | k+1, F, t, tr => stopEdge c V F t tr +
    ((mergers F).map fun G => ∫ u in (0:ℝ)..t,
      survival F u * finiteEdge c V k G (t-u) (segment c F u tr)).sum

def ancestral (c : Clock) (x : Alignment n s) : ℕ → Forest n → Trace n → ℝ
  | 0, _, tr => density x tr
  | k+1, F, tr => if count F = 0 then density x tr else
    ((mergers F).map fun G => ∫ u : ℝ in Set.Ioi 0,
      survival F u * ancestral c x k G (segment c F u tr)).sum

end
end SequenceML
