module
public import SiteFilter.Defs
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

def tail (b : ℝ) : ℕ → ℕ → ℝ
  | 0, t => if t = 0 then 1 else 0
  | n+1,t => b * tail b n (t-1) + (1-b) * tail b n t

end SiteFilter
