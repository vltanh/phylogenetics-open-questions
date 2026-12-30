module

public import Fragmentation.ClockDefs
public import Fragmentation.TensorDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

def rootRate (a d : ℕ) : ℝ :=
  if d + 1 = a then ∏ j ∈ range d, (pairs (j+2))⁻¹ else 0

/-- Finite edges carry their durations and event cutoffs. -/
inductive Calendar where
  | seed : Forest → Calendar
  | branch : ℕ → ℝ → Calendar → Calendar
  | join : AssemblyPlan → Calendar → Calendar → Calendar
  | cut : Calendar → Calendar

def Calendar.integrals : Calendar → Program
  | .seed F => .seed F
  | .branch n t P => .branch n (fun r => eventIntegral t r.sum) P.integrals
  | .join plan P Q => .join plan P.integrals Q.integrals
  | .cut P => P.integrals

def Calendar.table : Calendar → Schedule
  | .seed F => .seed F
  | .branch n t P => .branch n (history (Real.exp (-t))) P.table
  | .join plan P Q => .join plan P.table Q.table
  | .cut P => .cut P.table

def Calendar.root (P : Calendar) (n : ℕ) : Program :=
  .branch n (fun r => rootRate r.sum) P.integrals

def Calendar.output (P : Calendar) (n : ℕ) : Schedule :=
  .branch n (history 0) P.table

def cherry : Shape := .fork .tip .tip
def triple : Shape := .fork .tip cherry
def sourceTree : Shape := .fork triple triple
def balanced : Shape := .fork cherry cherry
def combTree : Shape := .fork .tip triple

def afterTwo (t u : Shape) : Prop := ∃ v ∈ t.next, u ∈ v.next

end Fragmentation
