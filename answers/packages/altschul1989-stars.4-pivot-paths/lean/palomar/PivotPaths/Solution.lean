module
public import PivotPaths.Comparison
public noncomputable section

namespace PivotPathsChallenge
open PivotPaths
open scoped BigOperators

theorem row_normalize {I : Type*} [Fintype I] (a x : I → ℝ) (aq s : ℝ) (hs : s ≠ 0) :
    row a x + aq*s=1 ↔ row a (fun i => x i/s) - 1/s = -aq :=
  PivotPaths.row_normalize a x aq s hs

theorem coordinate_inverse (s x : ℝ) (hs : s ≠ 0) :
    (1/(1/s)=s) ∧ (x/s)/(1/s)=x :=
  PivotPaths.coordinate_inverse s x hs

theorem linear_objective (N D s d τ : ℝ) (hs : s≠0) (h : s+d*τ≠0) :
    (N+D*τ)/(s+d*τ) = N/s+reduced N D s d*step s d τ :=
  PivotPaths.linear_objective N D s d τ hs h

theorem derivative_scale (N D s d : ℝ) (hs : s≠0) :
    reduced N D s d = s*rate N D s d :=
  PivotPaths.derivative_scale N D s d hs

theorem actual_derivative (N D s d : ℝ) (hs : s≠0) :
    HasDerivAt (fun τ : ℝ => (N+D*τ)/(s+d*τ)) (rate N D s d) 0 :=
  PivotPaths.actual_derivative N D s d hs

theorem ordered_step (s d t u : ℝ) (hs : 0<s) (ht : 0<s+d*t) (hu : 0<s+d*u) :
    step s d t < step s d u ↔ t<u :=
  PivotPaths.ordered_step s d t u hs ht hu

theorem positive_endpoint (s d N D T : ℝ) (hs : 0<s) (ht : 0<T) (hfeas : 0 ≤ s + d*T)
    (budget : s+d*T=0 → 0 ≤ N + D*T) (improve : s*D-N*d<0) :
    0<s+d*T :=
  PivotPaths.positive_endpoint s d N D T hs ht hfeas budget improve

theorem moved_coordinate (s d T v δ : ℝ) (hs : s≠0) (h : s+d*T≠0) :
    (v+δ*T)/(s+d*T) = v/s+(δ-v*d/s)*step s d T :=
  PivotPaths.moved_coordinate s d T v δ hs h

theorem blockers_match (s d T v δ : ℝ) (hs : 0<s) (hT : 0≤T) (hv : 0≤v)
    (h : 0<s+d*T) :
    blocking v δ T ↔ blocking (v/s) (δ-v*d/s) (step s d T) :=
  PivotPaths.blockers_match s d T v δ hs hT hv h

theorem choices_match {I : Type*} (r lp : I → ℝ) (s : ℝ) (hs : 0<s)
    (factor : ∀ i,lp i=s*r i) (i j : I) : (lp i<0 ↔ r i<0) ∧ (lp i≤lp j ↔ r i≤r j) :=
  PivotPaths.choices_match r lp s hs factor i j

theorem expected_steps {I : Type*} [Fintype I] (prob a b : I → ℝ) (pathwise : ∀ i,a i=b i) :
    (∑ i,prob i*a i)=∑ i,prob i*b i :=
  PivotPaths.expected_steps prob a b pathwise

end PivotPathsChallenge
