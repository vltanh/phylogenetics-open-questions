module
public import Parsimony.Equal
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def sn (p : ℝ) (n : ℕ) := present (perfect p n)
def dn (p : ℝ) (n : ℕ) := delta (perfect p n)

theorem perfect_rates (p : ℝ) (n : ℕ) : within p p (perfect p n) := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih => exact ⟨le_rfl,le_rfl,ih,ih⟩

theorem witness_rates (p : ℝ) (n : ℕ) : bounded (witness p n) p p :=
  ⟨le_rfl,le_rfl,⟨le_rfl,le_rfl⟩,perfect_rates p n,⟨le_rfl,le_rfl⟩,perfect_rates p n⟩

theorem stepS (p : ℝ) (n : ℕ) :
    sn p (n+1) = 2*sn p n - 3*(sn p n)^2/2 + (dn p n)^2/2 := by
  unfold sn dn
  rw [perfect,pairS]
  unfold getS
  ring

theorem stepD (p : ℝ) (n : ℕ) :
    dn p (n+1) = (1-2*p)*(2-sn p n)*dn p n := by
  unfold sn dn
  rw [perfect,pairD]
  unfold getD
  ring

variable {p : ℝ}

theorem s_bounds (hp : 0 < p) (hp' : p < 1/2) (n : ℕ) :
    1/2 ≤ sn p n ∧ sn p n ≤ 1 := by
  constructor
  · induction n with
    | zero => norm_num [sn,perfect,present]
    | succ n ih =>
      have a := (nonneg (weaken (perfect_rates p n) hp.le hp'.le)).1
      have hs : sn p n ≤ 1 := by unfold sn present; linarith
      rw [stepS]
      nlinarith [sq_nonneg (dn p n)]
  · have a := (nonneg (weaken (perfect_rates p n) hp.le hp'.le)).1
    unfold sn present
    linarith

theorem d_bounds (hp : 0 < p) (hp' : p < 1/2) (n : ℕ) :
    0 < dn p n ∧ dn p n ≤ 1-2*p := by
  have h : 0 < 1-2*p := by linarith
  constructor
  · induction n with
    | zero => simpa [dn,perfect,delta,present] using h
    | succ n ih =>
      rw [stepD]
      exact mul_pos (mul_pos h (by linarith [(s_bounds hp hp' n).2])) ih
  · have e := ceiling (perfect_rates p n) hp.le hp'.le
    have u := mul_le_mul_of_nonneg_left (s_bounds hp hp' n).2 h.le
    unfold sn at u
    unfold dn delta
    linarith

theorem cone (hp : 0 < p) (hp' : p < 1/2) (h : 2/3 ≤ 1-2*p) (n : ℕ) :
    2/3 ≤ sn p n ∧ 2*(sn p n - 2/3) ≤ dn p n := by
  induction n with
  | zero =>
    simp only [sn,dn,perfect,present,delta,tip_a,tip_w]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    obtain ⟨d,d'⟩ := d_bounds hp hp' n
    have sq := pow_le_pow_left₀ (by linarith) h₂ 2
    have k : (dn p n)^2 ≤ (1-2*p)*(2-sn p n)*dn p n := by
      have a : dn p n ≤ (1-2*p)*(2-sn p n) := by nlinarith [(s_bounds hp hp' n).2]
      nlinarith
    rw [stepS,stepD]
    constructor <;> nlinarith [sq_nonneg (sn p n - 2/3)]

theorem decreasing (hp : 0 < p) (hp' : p < 1/2) : Antitone (dn p) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : (1-2*p)*(2-sn p n) ≤ 1 := by
    by_cases a : 1-2*p ≤ 2/3
    · nlinarith [(s_bounds hp hp' n).1]
    by_cases b : 1-2*p ≤ 3/4
    · nlinarith [(cone hp hp' (le_of_not_ge a) n).1]
    obtain ⟨x,hx,hx',e⟩ := solve_corr (lt_of_not_ge b) (by linarith)
    obtain ⟨y,hy,hc,_⟩ := parameter hx hx' e
    have hl : base y < sn p n := (triangle hy hc (perfect_rates p n)).1
    have hh : (1-2*p)*(2-base y) = 1 := by
      rw [hc]
      unfold corr base
      field_simp
      ring
    nlinarith
  rw [stepD]
  simpa using mul_le_mul_of_nonneg_right h (d_bounds hp hp' n).1.le

theorem witness_gap (hp : 0 < p) (hp' : p < 1/2) (n : ℕ) :
    meanGap (witness p n) = (1-2*p)/4 *
      (2*sn p n*dn p n - (dn p n)^2 - ((1-2*p)*sn p n)^2) := by
  have s : 0 < present (perfect p n) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (s_bounds hp hp' n).1
  have hs : 0 < present (.tip p) := by simp [present]
  rw [formula _ ⟨hs,s,hs,s⟩]
  simp only [witness,bracket,sn,dn,← bias_eq _ s]
  have ht : bias (.tip p) = 1-2*p := by simp [bias,present]
  rw [ht]
  simp only [present,tip_a]
  ring

end Parsimony
