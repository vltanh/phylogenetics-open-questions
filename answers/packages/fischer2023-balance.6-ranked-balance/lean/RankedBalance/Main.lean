module
public import RankedBalance.Defs
public noncomputable section
namespace RankedBalance
open Filter Topology
open scoped BigOperators

theorem eventFormula (ps : Parents) (hp : valid ps) : B ps=score ps := by
  sorry

theorem extremes (n : ℕ) (hn : 2≤n) (p : Parents) (hp : p∈paths n) : (B p=0 ↔ p=cat n) ∧ B p≤maximumB n ∧ (B p=maximumB n ↔ p=oldest n) := by
  sorry

theorem cellUpdate (p q : Parents) (hp : valid p) (hq : valid q) (hl : p.length=q.length) (t j : ℕ) (ht : 2≤t ∧ t≤p.length+1) (hj : 1≤j ∧ j<t) : diff p q t j=diff p q (t-1) j+increment (rankAt p t) (rankAt q t) j := by
  sorry

theorem rowEnergy (p q : Parents) (hp : valid p) (hq : valid q) (hl : p.length=q.length) (t : ℕ) (ht : 2≤t ∧ t≤p.length+1) : (∑ j ∈ Finset.Icc 1 t, (diff p q t j)^2) = (∑ j ∈ Finset.Icc 1 (t-1), (diff p q (t-1) j)^2)+ ∑ j ∈ Finset.Ico (min (rankAt p t) (rankAt q t)) (max (rankAt p t) (rankAt q t)), (2*(increment (rankAt p t) (rankAt q t) j)*(diff p q (t-1) j)+1) := by
  sorry

theorem birthLaw (n t r : ℕ) (ht : 2≤t ∧ t<n) (hr : 1≤r ∧ r<t) : mean n (fun p => if rankAt p t=r then 1 else 0) = (2*r : ℝ)/((t:ℝ)*(t-1)) := by
  sorry

theorem finiteMoments (n : ℕ) (hn : 2≤n) : mean n (fun p => (B p : ℝ))=mu n ∧ variance n=∑ u ∈ Finset.Ico 3 n, (w n u)^2*eta u := by
  sorry

theorem varianceLimit : Tendsto (fun n : ℕ => variance n/(n:ℝ)^5) atTop (𝓝 (1/1125)) := by
  sorry

theorem gaussianLimit (x : ℝ) : Tendsto (fun n : ℕ => cdf n x) atTop (𝓝 (normal x)) := by
  sorry

theorem scaledScoreLimit : Tendsto (fun n : ℕ => mean n (fun p => ((B p : ℝ)/(maximumB n : ℝ)-2/3)^2)) atTop (𝓝 0) := by
  sorry

end RankedBalance
