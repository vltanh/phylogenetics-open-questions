module
public import Results
public import SeedBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

/-- The least positive card size at most n that identifies every n-tip host.
The convention for orders with an empty feasible set is zero. -/
noncomputable def number (m:Bool) (n:ℕ) : ℕ := by
  classical
  exact if h:∃ k, 0<k ∧ k≤n ∧ Finite.determines m n k then Nat.find h else 0

theorem determines_true (n k:ℕ) : Finite.determines true n k ↔ DeterminesMulti n k := by
  simp only [Finite.determines,DeterminesMulti,Finite.eq_multi]
theorem determines_false (n k:ℕ) : Finite.determines false n k ↔ DeterminesSet n k := by
  simp only [Finite.determines,DeterminesSet,Finite.eq_set]

theorem feasible {n : ℕ} (pos : 0<n) (m:Bool) : ∃k, 0<k ∧ k≤n ∧ Finite.determines m n k := by
  refine ⟨n,pos,le_rfl,?_⟩
  have det : DeterminesSet n n := by
    intro A B a b h;exact full_shape ((h _ a).mp (self_emb A)) (a.trans b.symm)
  cases m with
  | false=>exact (determines_false ..).mpr det
  | true=>
    apply (determines_true ..).mpr
    intro A B a b h
    exact full_shape ((positive_iff ..).mp ((h A a) ▸ self_positive A)) (a.trans b.symm)

theorem number_spec {n:ℕ} (pos:0<n) (m:Bool) :
    0<number m n ∧ number m n≤n ∧ Finite.determines m n (number m n) := by
  classical
  have ex:=feasible pos m
  simpa only [number,dite_eq_left ex] using Nat.find_spec ex

theorem number_le {n k:ℕ} {m:Bool} (pos:0<k) (size:k≤n) (h:Finite.determines m n k) :
    number m n≤k := by
  classical
  have ex:=feasible (show 0<n by omega) m
  simpa only [number,dite_eq_left ex] using Nat.find_min' ex ⟨pos,size,h⟩

theorem finite_number {n k m} (pos:0<k) (size:k≤n) (h:Finite.Exact m n k) : number m n=k := by
  apply Nat.le_antisymm (number_le pos size h.1)
  by_contra! lt
  exact h.2 _ lt (number_spec (by omega) m).2.2

theorem number_step_bound {n j:ℕ} (base:4^(j+1)≤n) : 5*2^j-1 ≤number true n := by
  have pos:0<n:=(Nat.pow_pos (by decide : 0<4)).trans_le base
  by_contra! lt
  exact multideck_lower _ _ _ base lt ((determines_true ..).mp (number_spec pos true).2.2)

/-- The three bounds stated for the actual minima in Theorem 1. -/
theorem reconstruction_numbers (n:ℕ) (start:4≤n) :
    (2*n+5)/3 ≤ number false n ∧ (5:ℝ)/4*Real.sqrt (2*n)-1 < (number true n:ℝ) ∧
    number true n ≤ (2*n+4)/3 := by
  have pos:0<n:=by omega
  have s:=(determines_false ..).mp (number_spec pos false).2.2
  have m:=(determines_true ..).mp (number_spec pos true).2.2
  refine ⟨?_,?_,number_le (by omega) (by omega) ((determines_true ..).mpr (multideck_two_thirds n start))⟩
  · by_contra! lt;exact Spine.set_lower n _ start lt s
  · have h:25*(n:ℝ)<8*((number true n:ℝ)+1)^2:=by exact_mod_cast multideck_square_improved start m
    have a:=Real.sq_sqrt (show 0≤2*(n:ℝ) by positivity)
    by_contra! v
    have prod:=mul_nonneg (show 0≤5*Real.sqrt (2*n)-4*((number true n:ℝ)+1) by linarith)
       (show 0≤5*Real.sqrt (2*n)+4*((number true n:ℝ)+1) by positivity)
    nlinarith

theorem number_strict {n:ℕ} (start:4≤n) (residue:n%3=2) : number true n<number false n := by
  obtain ⟨s,_,m⟩:=reconstruction_numbers n start;omega

theorem number_four_powers (j:ℕ) :
    (5:ℝ)/2*Real.sqrt (4^(j+1):ℕ)-1 ≤ (number true (4^(j+1)):ℝ) := by
  have h:=number_step_bound (n:=4^(j+1)) (j:=j) le_rfl
  have p:0<2^j:=Nat.two_pow_pos j
  have g:5*2^j≤number true (4^(j+1))+1:=by omega
  have sq:(2^j:ℝ)^2=4^j:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have r:Real.sqrt ((4^(j+1):ℕ):ℝ)=2*2^j:=by
    have hq:((4^(j+1):ℕ):ℝ)=(2*2^j:ℝ)^2:=by push_cast;rw [pow_succ];nlinarith
    rw [hq,Real.sqrt_sq (by positivity)]
  rw [r]
  have cast:5*(2:ℝ)^j≤(number true (4^(j+1)):ℝ)+1:=by exact_mod_cast g
  linarith
end TreeReconstruction
