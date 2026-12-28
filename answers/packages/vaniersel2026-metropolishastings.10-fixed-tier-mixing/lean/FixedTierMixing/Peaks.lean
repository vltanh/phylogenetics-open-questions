module

public import FixedTierMixing.Lower
public import FixedTierMixing.Lift

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:slow` -/
theorem two_peaks {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (q : Markov Q) (x y : V) (ne : x ≠ y) (missing : Q y x = 0)
    (T : ℕ) :
    ∃ μ : V → ℝ, (∀ v, 0 < μ v) ∧ (∑ v, μ v) = 1 ∧ μ x = μ y ∧
      ∀ t ≤ T, (3 : ℝ)/8 ≤ tv (metropolis Q μ) μ t x := by
  let n := (Fintype.card V : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ε : ℝ := 1 / (8 * (n + 1) * ((T : ℝ) + 1))
  have he : 0 < ε := by unfold ε; positivity
  let w := fun z : V => if z = x ∨ z = y then (1 : ℝ) else ε
  have hw (z) : 0 < w z := by unfold w; split <;> positivity
  let Z := ∑ z, w z
  have hZ : 2 ≤ Z := by
    have h := sum_le_univ_sum_of_nonneg (s:=({x,y} : Finset V)) (f:=w) (fun z => (hw z).le)
    change (∑ z ∈ ({x,y} : Finset V), w z) ≤ Z at h
    simpa [ne,w,one_add_one_eq_two] using h
  have hz : 0 < Z := by linarith
  let μ := fun z => w z / Z
  have pos (z) : 0 < μ z := div_pos (hw z) hz
  have eq : ∑ z, μ z = 1 := by
    unfold μ
    rw [← sum_div]
    exact div_self hz.ne'
  have peak : μ x = 1 / Z := by simp [μ,w]
  have half : μ x ≤ 1 / 2 := peak.le.trans (one_div_le_one_div_of_le (by norm_num) hZ)
  refine ⟨μ,pos,eq,by simp [μ,w],?_⟩
  have cap : (∑ z ∈ univ.erase x, μ z * Q z x) / μ x ≤ n * ε := by
    rw [div_le_iff₀ (pos x),mul_assoc]
    have bound (z) (h : z ∈ univ.erase x) : μ z * Q z x ≤ ε * μ x := by
      by_cases hy : z = y
      · rw [hy,missing,mul_zero]
        exact mul_nonneg he.le (pos x).le
      have small : μ z = ε * μ x := by
        simp [μ,w,hy,(mem_erase.mp h).1,div_eq_mul_inv]
      rw [small]
      exact mul_le_of_le_one_right (mul_nonneg he.le (pos x).le) (entry_le q _ _)
    refine (sum_le_sum bound).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_erase_le.trans
      (card_univ (α:=V)).le)) (mul_nonneg he.le (pos x).le)
  intro t ht
  refine le_trans ?_ (mh_bottleneck Q q μ pos eq x t)
  have h : t * (n * ε) ≤ 1 / 8 := by
    have t' : (t : ℝ) ≤ T := by exact_mod_cast ht
    unfold ε
    rw [← mul_assoc,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) t)]

end FixedTierMixing.Proof
