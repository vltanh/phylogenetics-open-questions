module
public import DoubleHits.Short
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

theorem fresh (a q : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    perSite a q 0 P g n = chain (fun f k => mix (a*q) (avg (P k) f) (f k)) g n := by
  induction n with
  | zero =>
    funext k
    simp [chain,perSite,start,tag,mix]
    ring
  | succ n ih =>
    funext k
    rw [chain,← ih]
    have e : refresh a 0 (tag a q 0 P g n) true = perSite a q 0 P g n := by
      funext y
      simp [perSite,refresh,mix]
    simp only [perSite,tag,step,e,refresh,zero_mul,sub_zero,one_mul,ite_true,
      Bool.false_eq_true,ite_false,mix,start]
    ring

theorem frozen (a q : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) (k : K) :
    perSite a q 1 P g n k =
      mix a (chain (fun f z => mix q (avg (P z) f) (f z)) g n k) (g k) := by
  have h : tag a q 1 P g n true =
        chain (fun f z => mix q (avg (P z) f) (f z)) g n ∧ tag a q 1 P g n false = g := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have e (s) : refresh a 1 (tag a q 1 P g n) s = tag a q 1 P g n s := by
        funext x
        simp [refresh,mix]
      constructor <;> funext x <;> simp [chain,tag,step,e,ih.1,ih.2]
  rw [perSite,start,h.1,h.2]

theorem loss_probability (a b : ℝ) : mix b 0 (mix a 0 1) = lost a b := by
  simp [mix,lost]

theorem condition_short (u q b : ℝ) (x y : ℝ)
    (t : x * (1 - same u q b 1 / 3) = 2/3 * same u q b 1)
    (v : y * (1 - (2 * same u q b 1 + same u q b 2)/3 + 2/9 * same u q b 1 ^ 2) =
      2/3 * (2 * same u q b 1 + same u q b 2 - 3 * same u q b 1 ^ 2))
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let r := 3*x/(2+x)
    let s := (y*(9+2*r^2)+18*r^2)/(6+3*y)-2*r
    r = same u q b 1 ∧ s = same u q b 2 := by
  intro r s
  have r1 : r = same u q b 1 := by
    apply (div_eq_iff (by linarith : 2+x ≠ 0)).mpr
    linear_combination 3*t
  refine ⟨r1,?_⟩
  dsimp [s]
  rw [r1,sub_eq_iff_eq_add]
  apply (div_eq_iff (by linarith : 6+3*y ≠ 0)).mpr
  linear_combination 9*v

end DoubleHits
