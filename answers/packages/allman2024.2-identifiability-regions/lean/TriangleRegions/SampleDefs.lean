module

public import TriangleRegions.ChartDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Test
open Polynomial

variable (d : Values)
def A := 1+C d.ratios.u*X
def F := 1+2*C d.ratios.u*X+C d.ratios.u*X^2
def D := C d.ratios.a*X*A d+C d.ratios.b*(1+X)
def N₁ := F d*(C d.ratios.u*X-C d.ratios.b)-A d*D d
def N₂ := F d*(1-C d.ratios.a*X)-(1+X)*D d
def E₁ := D d+C d.ratios.b-C d.ratios.u*X
def E₂ := D d+C d.ratios.a*C d.ratios.u*X^2-C d.ratios.u*X
def J := C d.ratios.u*X-C d.x*D d
def Y := X-C d.y*(1+X)
def Z := 1-C d.z*A d
def polys := [D d,N₁ d,E₁ d,N₂ d,E₂ d,J d,Y d,Z d]

def roots : List (Polynomial ℝ) → Finset ℝ
  | [] => ∅
  | f :: fs => f.roots.toFinset ∪ roots fs

def marks := insert (0 : ℝ) (insert (1/(d.z*d.ratios.u)) (roots (polys d)))
def adjacent (a b : ℝ) := a < b ∧ ∀ r ∈ marks d, r ≤ a ∨ b ≤ r
def samples := marks d ∪ (((marks d ×ˢ marks d).filter
  (fun z => adjacent d z.1 z.2)).image (fun t => (t.1+t.2)/2))

end Test

end TriangleRegions
