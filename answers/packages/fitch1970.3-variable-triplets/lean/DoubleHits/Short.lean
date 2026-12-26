module
public import DoubleHits.Tagged
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

theorem hit_two (a q b : ℝ) :
    perSite a q b changed double 2 0 =
      a*q * (2/3 * same (a*q) q b 1) := by
  norm_num [perSite,start,tag,step,refresh,avg,changed,double,Fin.sum_univ_succ,mix,same]
  ring

theorem hit_three (a q b : ℝ) :
    perSite a q b changed double 3 0 =
      a*q * (2/3 * (2 * same (a*q) q b 1 + same (a*q) q b 2) -
        14/9 * same (a*q) q b 1 ^ 2) := by
  norm_num [perSite,start,tag,step,refresh,avg,changed,double,Fin.sum_univ_succ,mix,same]
  ring

theorem ever_three (a q b : ℝ) :
    perSite a q b seen double 3 0 =
      a*q * (2/3 * (2 * same (a*q) q b 1 + same (a*q) q b 2) -
        4/3 * same (a*q) q b 1 ^ 2) := by
  norm_num [perSite,start,tag,step,refresh,avg,seen,double,Fin.sum_univ_succ,mix,same]
  ring

theorem short_values (N a q b : ℝ) (unit : N * (a*q) = 1) :
    expected N a q b 2 = 2/3 * same (a*q) q b 1 ∧
    expected N a q b 3 = 2/3 * (2 * same (a*q) q b 1 + same (a*q) q b 2) -
        14/9 * same (a*q) q b 1 ^ 2 ∧
    N * perSite a q b seen double 3 0 - expected N a q b 3 =
        2/9 * same (a*q) q b 1 ^ 2 := by
  simp only [expected,hit_two,hit_three,ever_three,← mul_assoc N (a*q),unit,one_mul,
    true_and]
  ring

theorem recover (N a q b : ℝ) (unit : N * (a*q) = 1) (var : q ≠ a*q) (mem : b ≠ 0) :
    let u := 1/N
    let r := 3/2 * expected N a q b 2
    let t := 3/2 * expected N a q b 3 - 2*r + 7/3*r^2
    let beta := (t-u)/(r-u)
    let inv := u + (r-u)/beta
    beta = b ∧ inv = q ∧ u/inv = a ∧ lost (u/inv) beta = lost a b := by
  intro u r t beta inv
  obtain ⟨two,three,_⟩ := short_values N a q b unit
  have uq : u = a*q := by
    exact (div_eq_iff (left_ne_zero_of_mul (by rw [unit]; norm_num : N*(a*q) ≠ 0))).mpr
      (by rw [mul_comm,unit])
  have qr : r-u = (q-a*q)*b := by dsimp [r]; rw [two,uq,same]; ring
  have qt : t-u = (q-a*q)*b^2 := by dsimp [t,r]; rw [two,three,uq,same,same]; ring
  have qb : beta = b := by
    dsimp [beta]
    rw [qr,qt]
    exact (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr var) mem)).mpr (by ring)
  have qi : inv = q := by dsimp [inv]; rw [qb,qr,uq,mul_div_cancel_right₀ _ mem]; ring
  have nz : q ≠ 0 := by intro h; simp [h] at unit
  rw [qi,qb,uq,mul_div_cancel_right₀ _ nz]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem lag_probability (a q b : ℝ) (j : ℕ) :
    let move := fun f : Bool → ℝ => fun s => mix b (f s) (mix a (f true) (f false))
    let risk := fun s : Bool => if s then q else 0
    chain move risk j true = same (a*q) q b j := by
  intro move risk
  have fixed (n : ℕ) : mix a (chain move risk n true) (chain move risk n false) = a*q := by
    induction n with
    | zero => simp [chain,risk,mix]
    | succ n ih =>
      let f := chain move risk n
      change mix a (move f true) (move f false) = _
      have h (t) : move f t = mix b (f t) (a*q) := by rw [← ih]
      rw [h,h]
      change mix a (mix b (f true) (a*q)) (mix b (f false) (a*q)) = _
      change mix a (f true) (f false) = _ at ih
      unfold mix at *
      linear_combination b*ih
  induction j with
  | zero => simp [chain,risk,same]
  | succ j ih =>
    simp only [chain,move] at *
    rw [fixed,ih]
    unfold mix same
    rw [pow_succ]
    ring

end DoubleHits
