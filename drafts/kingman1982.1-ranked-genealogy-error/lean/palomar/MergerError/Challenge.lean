module
public import Mathlib
@[expose] public noncomputable section
namespace MergerError
open scoped BigOperators Classical
abbrev Rates (k : ℕ) := Fin k → ℝ
abbrev Waits (k : ℕ) := Fin k → ℕ
abbrev Choices (k : ℕ) := (i : Fin k) → Fin ((i.val+2).choose 2)
def valid {k : ℕ} (a q p : Rates k) := (∀ i,0≤a i ∧ a i≤q i ∧ 0<q i ∧ q i≤1) ∧
  (∀ i,0<p i ∧ p i<1)
def weight {k : ℕ} (a q : Rates k) (w : Waits k) := ∏ i,a i*(1-q i)^w i
def binaryMass {k : ℕ} (a q : Rates k) := ∏ i,a i/q i
def overlap {k : ℕ} (a q p : Rates k) := ∑' w : Waits k,min (weight a q w) (weight p p w)
-- A full binary history has an ordered uniform pair choice at every stage.
-- The other histories can be represented by a single atom for this comparison,
-- since the Kingman record assigns them all zero probability.
def timedTV {k : ℕ} (a q p : Rates k) :=
  (|1-binaryMass a q| + ∑ z : Choices k, ∑' w : Waits k,
    |weight a q w/(Fintype.card (Choices k):ℝ)-weight p p w/(Fintype.card (Choices k):ℝ)|)/2
def rankedTV {k : ℕ} (a q : Rates k) :=
  (|1-binaryMass a q|+∑ z : Choices k,
    |binaryMass a q/(Fintype.card (Choices k):ℝ)-1/(Fintype.card (Choices k):ℝ)|)/2
def affinity {k : ℕ} (a q p : Rates k) :=
  ∑ z : Choices k, ∑' w : Waits k, Real.sqrt
    ((weight a q w/(Fintype.card (Choices k):ℝ))*(weight p p w/(Fintype.card (Choices k):ℝ)))
def floorConditions {k : ℕ} (a q p : Rates k) := (∀ i,p i≤q i) ∧ (∏ i,a i)≤∏ i,p i
def boxOverlap {k : ℕ} (a q p : Rates k) (stop : Fin k → ℕ) :=
  ∑ v : ((i : Fin k) → Fin (stop i)),min (weight a q (fun i => (v i).val))
      (weight p p (fun i => (v i).val))
def tail {k : ℕ} (q : Rates k) (stop : Fin k → ℕ) := 1-∏ i,(1-(1-q i)^stop i)
def wfNo (N b : ℕ) : ℝ := ∏ j∈Finset.range b,(1-(j:ℝ)/N)
def wfA (N b : ℕ) : ℝ := ((b.choose 2:ℕ):ℝ)/N*wfNo N (b-1)
def wfQ (N b : ℕ) : ℝ := 1-wfNo N b
def wfP (N b : ℕ) : ℝ := 1-(1-(1:ℝ)/N)^(b.choose 2)
def levels {k : ℕ} (f : ℕ → ℝ) : Rates k := fun i => f (i.val+2)
def wfTV (N n : ℕ) := timedTV (levels (k:=n-1) (wfA N)) (levels (wfQ N)) (levels (wfP N))
def wfProduct (N n : ℕ) := ∏ i : Fin (n-1),wfA N (i.val+2)/wfQ N (i.val+2)
end MergerError

namespace MergerErrorChallenge
open MergerError Set Filter
open scoped BigOperators Topology Classical

theorem three_jump (c t : ℝ) (hc : 0<c) (ht : 0≤t) (prob : t≤c) :
    let z := t/(3*c-2*t)
    0≤z ∧ z≤1 ∧ 3*z/(1+2*z)=t/c := by
  sorry

theorem zero_wait {k : ℕ} (a q : Rates k) :
    weight a q (fun _ => 0)=∏ i,a i := by
  sorry

theorem path_domination {k : ℕ} (a q p : Rates k) (hv : valid a q p) (h : floorConditions a q p)
    (w : Waits k) : weight a q w≤weight p p w := by
  sorry

theorem domination_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    (∀ w,weight a q w≤weight p p w) ↔ floorConditions a q p := by
  sorry

theorem timed_overlap {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    timedTV a q p=1-overlap a q p := by
  sorry

theorem ranked_distance {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    rankedTV a q=1-binaryMass a q := by
  sorry

theorem floor_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    timedTV a q p=1-binaryMass a q ↔ floorConditions a q p := by
  sorry

theorem zero_binary {k : ℕ} (a q p : Rates k) (hv : valid a q p) (i : Fin k) (hi : a i=0) :
    timedTV a q p=1 ∧ rankedTV a q=1 := by
  sorry

theorem affinity_product {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    affinity a q p=∏ i,Real.sqrt (a i*p i)/(1-Real.sqrt ((1-q i)*(1-p i))) := by
  sorry

theorem box_bound {k : ℕ} (a q p : Rates k) (hv : valid a q p) (stop : Fin k → ℕ) :
    0≤overlap a q p-boxOverlap a q p stop ∧
    overlap a q p-boxOverlap a q p stop≤min (binaryMass a q*tail q stop) (tail p stop) := by
  sorry

theorem wfNo_succ (N b : ℕ) : wfNo N (b+1)=wfNo N b*(1-(b:ℝ)/N) := by
  sorry

theorem wf_pair (N : ℕ) : wfA N 2=(1:ℝ)/N ∧ wfQ N 2=(1:ℝ)/N ∧ wfP N 2=(1:ℝ)/N := by
  sorry

theorem wf_sandwich (N b : ℕ) (hb : 2≤b) (hN : b≤N) :
    wfA N b≤wfP N b ∧ wfP N b≤wfQ N b := by
  sorry

theorem wf_valid (N n : ℕ) (hn : 2≤n) (hN : n≤N) :
    valid (levels (k:=n-1) (wfA N)) (levels (wfQ N)) (levels (wfP N)) ∧
    ∀ i : Fin (n-1),0<wfA N (i.val+2) := by
  sorry

theorem wf_exact (N n : ℕ) (hn : 2≤n) (hN : n≤N) : wfTV N n=1-wfProduct N n := by
  sorry

theorem wf_optimal (N n : ℕ) (hn : 2≤n) (hN : n≤N) (p : Rates (n-1))
    (hp : ∀ i,0<p i ∧ p i<1) :
    wfTV N n≤timedTV (levels (wfA N)) (levels (wfQ N)) p := by
  sorry

theorem wf_critical (n : ℕ → ℕ) (c : ℝ) (hc : 0≤c)
    (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop (nhds c)) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds (1-Real.exp (-c^3/12))) := by
  sorry

theorem wf_supercritical (n : ℕ → ℕ) (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop atTop) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds 1) := by
  sorry
end MergerErrorChallenge
