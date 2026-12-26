module
public import SiteConsistency.DPSum
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem count (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) :
    countSets B w a b = (if optimum B w (a+1) b=bestChild B w a b then countSets B w (a+1) b else 0) +
      (ends B a b).sum (fun k => if optimum B w a k+optimum B w (k+1) b=bestChild B w a b
        then countSets B w a k*countSets B w (k+1) b else 0) := by
  classical
  have h := sum_rec B w ok pos a b hab (fun _ => 1)
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_one,countSets] using h

end SiteConsistency.DP
