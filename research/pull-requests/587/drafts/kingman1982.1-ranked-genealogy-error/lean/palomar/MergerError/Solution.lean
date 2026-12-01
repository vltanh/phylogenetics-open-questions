module
public import MergerError.Main
public noncomputable section

namespace MergerErrorChallenge
open MergerError Set Filter
open scoped BigOperators Topology Classical

theorem three_jump (c t : ℝ) (hc : 0<c) (ht : 0≤t) (prob : t≤c) :
    let z := t/(3*c-2*t)
    0≤z ∧ z≤1 ∧ 3*z/(1+2*z)=t/c := by
  exact MergerError.three_jump c t hc ht prob

theorem zero_wait {k : ℕ} (a q : Rates k) :
    weight a q (fun _ => 0)=∏ i,a i := by
  exact MergerError.zero_wait a q

theorem path_domination {k : ℕ} (a q p : Rates k) (hv : valid a q p) (h : floorConditions a q p)
    (w : Waits k) : weight a q w≤weight p p w := by
  exact MergerError.path_domination a q p hv h w

theorem domination_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    (∀ w,weight a q w≤weight p p w) ↔ floorConditions a q p := by
  exact MergerError.domination_iff a q p hv ha

theorem timed_overlap {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    timedTV a q p=1-overlap a q p := by
  exact MergerError.timed_overlap a q p hv

theorem ranked_distance {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    rankedTV a q=1-binaryMass a q := by
  exact MergerError.ranked_distance a q p hv

theorem floor_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    timedTV a q p=1-binaryMass a q ↔ floorConditions a q p := by
  exact MergerError.floor_iff a q p hv ha

theorem zero_binary {k : ℕ} (a q p : Rates k) (hv : valid a q p) (i : Fin k) (hi : a i=0) :
    timedTV a q p=1 ∧ rankedTV a q=1 := by
  exact MergerError.zero_binary a q p hv i hi

theorem affinity_product {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    affinity a q p=∏ i,Real.sqrt (a i*p i)/(1-Real.sqrt ((1-q i)*(1-p i))) := by
  exact MergerError.affinity_product a q p hv

theorem box_bound {k : ℕ} (a q p : Rates k) (hv : valid a q p) (stop : Fin k → ℕ) :
    0≤overlap a q p-boxOverlap a q p stop ∧
    overlap a q p-boxOverlap a q p stop≤min (binaryMass a q*tail q stop) (tail p stop) := by
  exact MergerError.box_bound a q p hv stop

theorem wfNo_succ (N b : ℕ) : wfNo N (b+1)=wfNo N b*(1-(b:ℝ)/N) := by
  exact MergerError.wfNo_succ N b

theorem wf_pair (N : ℕ) : wfA N 2=(1:ℝ)/N ∧ wfQ N 2=(1:ℝ)/N ∧ wfP N 2=(1:ℝ)/N := by
  exact MergerError.wf_pair N

theorem wf_sandwich (N b : ℕ) (hb : 2≤b) (hN : b≤N) :
    wfA N b≤wfP N b ∧ wfP N b≤wfQ N b := by
  exact MergerError.wf_sandwich N b hb hN

theorem wf_valid (N n : ℕ) (hn : 2≤n) (hN : n≤N) :
    valid (levels (k:=n-1) (wfA N)) (levels (wfQ N)) (levels (wfP N)) ∧
    ∀ i : Fin (n-1),0<wfA N (i.val+2) := by
  exact MergerError.wf_valid N n hn hN

theorem wf_exact (N n : ℕ) (hn : 2≤n) (hN : n≤N) : wfTV N n=1-wfProduct N n := by
  exact MergerError.wf_exact N n hn hN

theorem wf_optimal (N n : ℕ) (hn : 2≤n) (hN : n≤N) (p : Rates (n-1))
    (hp : ∀ i,0<p i ∧ p i<1) :
    wfTV N n≤timedTV (levels (wfA N)) (levels (wfQ N)) p := by
  exact MergerError.wf_optimal N n hn hN p hp

theorem wf_critical (n : ℕ → ℕ) (c : ℝ) (hc : 0≤c)
    (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop (nhds c)) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds (1-Real.exp (-c^3/12))) := by
  exact MergerError.wf_critical n c hc h scale

theorem wf_supercritical (n : ℕ → ℕ) (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop atTop) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds 1) := by
  exact MergerError.wf_supercritical n h scale
end MergerErrorChallenge
