module
public import PathAdequacy.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n : ℕ}

private lemma reset_size (i : Fin n) : (1 : ℝ) ≤ n := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)

private lemma reset_sum (v : ℝ) (i : Fin n) : (∑ j, reset n v i j) = 1 := by
  have hn : (0 : ℝ) < n := zero_lt_one.trans_le (reset_size i)
  simp only [reset, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  field_simp
  ring

theorem reset_law (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 1) (i : Fin n) :
    (∀ j, 0 ≤ reset n v i j) ∧ (∑ j, reset n v i j) = 1 := by
  refine ⟨fun j => ?_, reset_sum v i⟩
  unfold reset
  apply add_nonneg (div_nonneg (sub_nonneg.mpr hi) (Nat.cast_nonneg n))
  split
  · exact lo
  exact le_rfl

private lemma reset_right (v : ℝ) (f : Fin n → ℝ) (j : Fin n) :
    (∑ k, f k * reset n v k j) = (∑ k, f k) * ((1-v)/n) + f j * v := by
  simp [reset, mul_add, sum_add_distrib, ← sum_mul, mul_ite]

private lemma reset_symm (v : ℝ) (i j : Fin n) : reset n v i j = reset n v j i := by
  simp [reset, eq_comm]

theorem reset_mul (u v : ℝ) (i j : Fin n) :
    (∑ k, reset n u i k * reset n v k j) = reset n (u*v) i j := by
  rw [reset_right v (reset n u i) j, reset_sum]
  unfold reset
  split <;> ring

theorem sister_law (v : ℝ) (i : Fin n) :
    (∑ j, reset n v i j ^ 2) = 1 - sisterDiff n v := by
  have hn : (0 : ℝ) < n := zero_lt_one.trans_le (reset_size i)
  calc
    _ = ∑ j, reset n v i j * reset n v j i := by
      apply sum_congr rfl
      intro j _
      rw [sq, reset_symm v j i]
    _ = reset n (v*v) i i := reset_mul v v i i
    _ = _ := by
      simp only [reset, ite_true, sisterDiff]
      field_simp
      ring

private lemma same_denom {s : ℝ} (hs : 1 ≤ s) (v : ℝ) :
    0 < 1 + (s-1)*v^2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg v))

theorem triple_law (v w : ℝ) (i : Fin n) :
    (∑ j, reset n v i j ^ 2 * reset n w i j) =
      (1-sisterDiff n v)*(1-outGivenSame n v w) := by
  have hn : (0 : ℝ) < n := zero_lt_one.trans_le (reset_size i)
  have hd := same_denom (reset_size i) v
  calc
    _ = (∑ j, reset n v i j ^ 2) * ((1-w)/n) + reset n v i i ^ 2 * w := by
      simp_rw [reset_symm w i]
      exact reset_right w (fun j => reset n v i j ^ 2) i
    _ = _ := by
      rw [sister_law]
      simp only [reset, ite_true, sisterDiff, outGivenSame]
      field_simp
      ring

theorem distinct_law (s v w : ℝ) (hs : 2 ≤ s) (lo : 0 ≤ v) :
    1 - (1-sisterDiff s v) - 2*(1/s+(s-1)/s*v*w) +
      2*(1-sisterDiff s v)*(1-outGivenSame s v w) =
        sisterDiff s v * outGivenDiff s v w := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hd := same_denom hs1 v
  have hv : 0 < 1 + v := by positivity
  unfold sisterDiff outGivenSame outGivenDiff
  field_simp
  ring

/-- Clearing the denominators of the odds difference gives a quadratic in
the outgroup parameter. For s ≥ 2, its value times v is the weighted
endpoint sum plus a nonnegative multiple of w(v-w). -/
private lemma odds_identity {s v : ℝ} (hs : 1 ≤ s) (hv : 0 ≤ v) (w : ℝ) :
    v * s^2 * (1+v) * (1+(s-1)*v^2) *
      (3 * outGivenSame s v w * (1-outGivenDiff s v w)
       - 2 * outGivenDiff s v w * (1-outGivenSame s v w)) =
    (v-w) * (2*(2*s-1)*(1+v)*(1+(s-1)*v^2)) +
      w * (2*(1-v) * ((s-1)*v^2 * (3*(s-1) - (s-2)^2*v*(1-v))
        + (2*s-1)*(2*v+1))) +
      2*v^3*w*(s-2)*(s-1)*(v-w)*(2+(s-2)*v) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hd := same_denom hs v
  have hv' : 0 < 1 + v := by positivity
  unfold outGivenSame outGivenDiff
  field_simp
  ring

theorem odds (s v w : ℝ) (hl : 2 ≤ s) (hu : s ≤ 20)
    (lo : 9/10 ≤ v) (hi : v ≤ 1) (wl : 0 ≤ w) (wh : w ≤ v) :
    2 * outGivenDiff s v w * (1-outGivenSame s v w) ≤
      3 * outGivenSame s v w * (1-outGivenDiff s v w) := by
  have hs : 1 ≤ s := by linarith
  have hs1 : 0 ≤ s-1 := sub_nonneg.mpr hs
  have hs2 : 0 ≤ s-2 := sub_nonneg.mpr hl
  have hs3 : 0 ≤ 2*s-1 := by linarith
  have hv : 0 < v := by linarith
  have hv1 : 0 ≤ 1-v := sub_nonneg.mpr hi
  have hw : 0 ≤ v-w := sub_nonneg.mpr wh
  have sq : (s-2)^2 ≤ 18*(s-1) := by nlinarith
  have time : v*(1-v) ≤ 1/10 := by nlinarith
  have inner : 0 ≤ 3*(s-1) - (s-2)^2*v*(1-v) := by
    rw [sub_nonneg, mul_assoc]
    exact (mul_le_mul sq time (by positivity) (by positivity)).trans (by linarith)
  have hs0 : 0 < s := by linarith
  have pos : 0 < v * s^2 * (1+v) * (1+(s-1)*v^2) := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ pos
  rw [odds_identity hs hv.le w]
  positivity

theorem early (s v : ℝ) (hs : 3 ≤ s) (lo : 0 ≤ v) (hi : v ≤ 9/10) :
    19/150 ≤ sisterDiff s v := by
  have hs0 : 0 < s := by linarith
  have a : 2/3 ≤ (s-1)/s := (le_div_iff₀ hs0).mpr (by linarith)
  have b : 19/100 ≤ 1-v^2 := by nlinarith
  calc
    (19:ℝ)/150 = 2/3 * (19/100) := by norm_num
    _ ≤ sisterDiff s v := mul_le_mul a b (by norm_num) (by linarith)

end PathAdequacy
