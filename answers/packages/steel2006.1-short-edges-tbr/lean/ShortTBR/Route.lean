module
public import ShortTBR.Small
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {u P : ℝ} {r : Route} {c : Cut}

theorem original_valid (v : r.valid u P) {q : ℝ} (l : u ≤ q) (h : q ≤ P) :
    within u P (r.original q) := by
  induction r generalizing q with
  | tip => exact ⟨l,h⟩
  | pair => exact ⟨l,h,v⟩
  | step t p s ih =>
    obtain ⟨a,x,y,_,b⟩ := v
    exact ⟨l,h,a,ih b x y⟩

theorem parity_bounds (hu : 0 < u) (hp : P ≤ 1/2) (v : r.valid u P) :
    0 ≤ r.parity ∧ r.parity ≤ 1/2 ∧ (r.moved → u ≤ r.parity) := by
  induction r with
  | tip | pair => simp [Route.parity,Route.moved]
  | step t q s ih =>
    obtain ⟨_,a,b,_,z⟩ := v
    obtain ⟨l,h,_⟩ := ih z
    have nn : 0 ≤ 1-2*q := by linarith
    simp only [Route.parity,Route.moved]
    constructor
    · nlinarith
    exact ⟨by nlinarith,fun _ => by nlinarith⟩

theorem total_parity (hu : 0 < u) (hp : P ≤ 1/2) (v : c.valid u P) :
    u ≤ c.parity ∧ c.parity ≤ 1/2 := by
  obtain ⟨_,_,l,r,h⟩ := v
  obtain ⟨a,b,g⟩ := parity_bounds hu hp l
  obtain ⟨p,q,t⟩ := parity_bounds hu hp r
  unfold Cut.parity
  constructor
  · rcases h with h|h
    · nlinarith [g h]
    nlinarith [t h]
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr q)]

theorem pointwise_change (a b : Both) :
    change a b = -1 ∨ change a b = 0 ∨ change a b = 1 := by
  unfold change conflict
  split_ifs <;> norm_num

end ShortTBR
