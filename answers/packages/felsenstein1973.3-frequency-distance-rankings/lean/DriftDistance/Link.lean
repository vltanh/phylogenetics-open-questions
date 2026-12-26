module
public import DriftDistance.Radical
public import DriftDistance.Nuisance
@[expose] public noncomputable section
namespace DriftDistance
open Finset

def affinitySq {N : ℕ} (i j : Count N) : ℝ :=
  let a : ℕ := i.val*j.val
  let b : ℕ := (N-i.val)*(N-j.val)
  (Real.sqrt a + Real.sqrt b)^2

theorem affinity_formula {N : ℕ} (i j : Count N) :
    affinitySq i j = (conjScore i j).1 + Real.sqrt (conjScore i j).2 := by
  let a : ℕ := i.val*j.val
  let b : ℕ := (N-i.val)*(N-j.val)
  have e : conjScore i j = ((a:ℤ)+b,4*(a:ℤ)*b) := by
    simp [a,b,conjScore,Nat.cast_sub (show i.val ≤ N by omega),Nat.cast_sub (show j.val ≤ N by omega)]
  rw [e]
  change (Real.sqrt a + Real.sqrt b)^2 =
    ((↑a+↑b:ℤ):ℝ) + Real.sqrt ((4*(a:ℤ)*b:ℤ):ℝ)
  push_cast
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
  norm_num
  ring

theorem chord_order {N : ℕ} (v : Obs (Count N)) (i : I) :
    i ∈ chordOut v ↔ ∀ j, affinitySq (v.left j) (v.right j) ≤ affinitySq (v.left i) (v.right i) := by
  have pos (u w : Count N) : 0 ≤ (conjScore u w).2 := by
    simp only [conjScore]
    have h : 0 ≤ (N:ℤ)-u.val := by omega
    have g : 0 ≤ (N:ℤ)-w.val := by omega
    positivity
  rw [chordOut,mem_filter,and_iff_right (mem_univ _)]
  apply forall_congr'
  intro j
  dsimp only
  rw [radical_order _ _ _ (pos ..) (pos ..),affinity_formula,affinity_formula,Int.cast_sub]
  constructor <;> intro <;> linarith

theorem kur_frequency {N : ℕ} (hN : 0 < N) (i j : Count N) :
    let p := (i.val:ℚ)/N
    let q := (j.val:ℚ)/N
    (p-q)^2/(p+q) + ((1-p)-(1-q))^2/((1-p)+(1-q)) = kur i j / N := by
  dsimp only
  have h : (N:ℚ) ≠ 0 := by positivity
  rw [show 1-(i.val:ℚ)/N=((N:ℚ)-i.val)/N by field_simp,
    show 1-(j.val:ℚ)/N=((N:ℚ)-j.val)/N by field_simp]
  simp only [←sub_div,←add_div,div_pow,kur]
  rw [show (N:ℚ)-i.val+(N-j.val)=2*N-i.val-j.val by ring,
    show ((N:ℚ)-i.val-(N-j.val))^2=((i.val:ℚ)-j.val)^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [h]

theorem profiled_rule (q : Policy) (hq : Stochastic q) :
    let U := fun v => best (unknownRoot v)
    let V := fun v => best (ages 2 v)
    refPay q 3 U + (margin true:ℝ)/2 ≤ agreement 2 3 1 chordOut U ∨
    refPay q 2 V + (margin true:ℝ)/2 ≤ agreement 2 2 1 kurOut V := by
  intro U V
  have a : U = fun v => best (Pr (2:Count 4) 3 1 v) := funext fun v => (nuisance_sets v).2
  have b : V = fun v => best (Pr (2:Count 4) 2 1 v) := funext fun v => (nuisance_sets v).1
  rw [a,b]
  exact no_uniform_rule q hq true
end DriftDistance
