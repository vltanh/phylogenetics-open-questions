module

public import Fragmentation.KernelDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

structure Axis where
  cap : ℕ
  mass : ℕ → ℝ

abbrev Axes := List Axis

def Axis.read (A : Axis) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range A.cap, A.mass (j + 1) * f (j + 1)

def dirac (n : ℕ) : Axis := ⟨n, fun k => if k = n then 1 else 0⟩

def Axis.step (A : Axis) (x y : ℝ) : Axis :=
  ⟨A.cap, fun k => A.read (fun a =>
    oneTag x y a (fun j => if k = j then 1 else 0))⟩

def Axis.fuse (A B : Axis) : Axis :=
  ⟨A.cap + B.cap, fun k =>
    A.read (fun a => B.read (fun b =>
      if k = a+b then ((a+b-2).choose (a-1) : ℝ) else 0))⟩

def tensor : Axes → (Counts → ℝ) → ℝ
  | [], f => f []
  | A :: L, f => A.read (fun a => tensor L (fun r => f (a :: r)))

def capacity (L : Axes) : ℕ := (L.map Axis.cap).sum

def fuseAt : ℕ → Axes → Axes
  | 0, A :: B :: L => A.fuse B :: L
  | n + 1, A :: L => A :: fuseAt n L
  | _, L => L

def axesOp : AssemblyOp → Axes → Axes
  | .swap n, L => swapAt n L
  | .glue n, L => fuseAt n L

def axesPlan : AssemblyPlan → Axes → Axes
  | [], L => L
  | op :: plan, L => axesPlan plan (axesOp op L)

abbrev Mixture := List (ℝ × Axes)

def mass (M : Mixture) (f : Counts → ℝ) : ℝ :=
  sumR M (fun z => z.1 * tensor z.2 f)

def gridRows (N : ℕ) (c : ℕ → ℕ → ℝ) (L : Axes) : Mixture :=
  (univ : Finset (Node N)).toList.flatMap (fun i =>
    (univ : Finset (Node N)).toList.map (fun j =>
      (coefficient N c i j, L.map (fun A => A.step (grid i) (grid j)))))

def advance (n : ℕ) (c : ℕ → ℕ → ℝ) (M : Mixture) : Mixture :=
  M.flatMap (fun z =>
    let N := max n (capacity z.2)
    (gridRows N (fun a d => if d ≤ n then c a d else 0) z.2).map
      (fun u => (z.1 * u.1, u.2)))

def combine (plan : AssemblyPlan) (M R : Mixture) : Mixture :=
  M.flatMap (fun z => R.map (fun u => (z.1 * u.1, axesPlan plan (z.2 ++ u.2))))

/-- All positive coordinate vectors in the box of a tensor. -/
def box : Axes → List Counts
  | [] => [[]]
  | A :: L => (List.range A.cap).flatMap (fun j => (box L).map (fun s => (j+1) :: s))

def keys (M : Mixture) : List Counts := (M.flatMap (fun z => box z.2)).toFinset.toList

def pack (M : Mixture) : Mixture :=
  (keys M).map (fun r => (mass M (fun s => if s = r then 1 else 0), r.map dirac))

/-- A cut requests an explicit table at this position of the program. -/
inductive Schedule where
  | seed : Forest → Schedule
  | branch : ℕ → (ℕ → ℕ → ℝ) → Schedule → Schedule
  | join : AssemblyPlan → Schedule → Schedule → Schedule
  | cut : Schedule → Schedule

def Schedule.program : Schedule → Program
  | .seed F => .seed F
  | .branch n c P => .branch n (fun r => c r.sum) P.program
  | .join plan P Q => .join plan P.program Q.program
  | .cut P => P.program

def Schedule.rows : Schedule → Mixture
  | .seed F => [(weight F, (counts F).map dirac)]
  | .branch n c P => advance n c P.rows
  | .join plan P Q => combine plan P.rows Q.rows
  | .cut P => pack P.rows

end Fragmentation
