module
public import QuartetBootstrap.Bounds
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap

open scoped Classical

namespace SD

def low (l : List Datum) (g : Datum → ℕ) (k : ℕ) : ℕ :=
  (l.map fun a => a.mass * (g a - 8)^k).sum

def high (l : List Datum) (g : Datum → ℕ) (k : ℕ) : ℕ :=
  (l.map fun a => a.mass * (g a + 8)^k).sum

lemma raw_bounds (l : List Datum) (f : Counts → ℝ) (g : Datum → ℕ)
    (h : ∀ a ∈ l, 0 ≤ f a.count ∧ Datum.Close (g a) (f a.count)) (k : ℕ) :
    (low l g k : ℝ) ≤ (4 * Datum.scale)^k *
        (l.map fun a => (a.mass : ℝ) * f a.count ^ k).sum ∧
    (4 * Datum.scale)^k * (l.map fun a => (a.mass : ℝ) * f a.count ^ k).sum ≤
      (high l g k : ℝ) := by
  induction l with
  | nil => simp [low,high]
  | cons a l ih =>
    obtain ⟨pos,close⟩ := h a List.mem_cons_self
    have c := abs_le.mp close
    have x : 0 ≤ 4 * Datum.scale * f a.count := by unfold Datum.scale; positivity
    have lower : ((g a - 8 : ℕ) : ℝ) ≤ 4 * Datum.scale * f a.count := by
      rcases le_total 8 (g a) with big | small
      · rw [Nat.cast_sub big]; norm_num; linarith only [c.1]
      · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero]; exact x
    have upper : 4 * Datum.scale * f a.count ≤ ((g a + 8 : ℕ) : ℝ) := by
      rw [Nat.cast_add]; norm_num; linarith only [c.2]
    have left := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lower k)
      (Nat.cast_nonneg (α := ℝ) a.mass)
    have right := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x upper k)
      (Nat.cast_nonneg (α := ℝ) a.mass)
    have tail := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [mul_pow, mul_left_comm (a.mass : ℝ)] at left
    rw [mul_pow, mul_left_comm (a.mass : ℝ)] at right
    simp only [low,high,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,mul_add] at tail ⊢
    rw [Nat.cast_add] at right
    exact ⟨add_le_add left tail.1,add_le_add right tail.2⟩

lemma root_interval (X Y : ℝ) (n t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (lo : (((2*t-1 : ℕ) : ℝ) * 20000000000000 * n)^2 + (4 * Datum.scale * X)^2 <
      (4 * Datum.scale)^2 * Y * n)
    (hi : (4 * Datum.scale)^2 * Y * n <
      (((2*t+1 : ℕ) : ℝ) * 20000000000000 * n)^2 + (4 * Datum.scale * X)^2) :
    |Real.sqrt (Y / n - (X / n)^2) - (t:ℝ) / 100000| < 0.000005 := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pt : (0:ℝ) < t := by exact_mod_cast ht
  have scale : 0 ≤ (4 * Datum.scale * n)^2 := sq_nonneg _
  have eq : (4 * Datum.scale * n)^2 * (Y / n - (X / n)^2) =
      (4 * Datum.scale)^2 * Y * n - (4 * Datum.scale * X)^2 := by
    field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ 2*t)] at lo
  push_cast at lo hi
  unfold Datum.scale at lo hi eq scale
  have left : (t:ℝ) / 100000 - 0.000005 < Real.sqrt (Y / n - (X / n)^2) := by
    apply Real.lt_sqrt_of_sq_lt
    apply lt_of_mul_lt_mul_left _ scale
    rw [eq]
    linarith only [lo]
  have right : Real.sqrt (Y / n - (X / n)^2) < (t:ℝ) / 100000 + 0.000005 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    apply lt_of_mul_lt_mul_left _ scale
    rw [eq]
    linarith only [hi]
  rw [abs_lt]
  constructor <;> linarith only [left,right]

end SD

def verifySD (l : List Datum) (g : Datum → ℕ) (n t : ℕ) : Bool :=
  decide (((2*t-1) * 20000000000000 * n)^2 + (SD.high l g 1)^2 < SD.low l g 2 * n) &&
  decide (SD.high l g 2 * n < ((2*t+1) * 20000000000000 * n)^2 + (SD.low l g 1)^2)

theorem sd_bound (l : List Datum) (f : Counts → ℝ) (g : Datum → ℕ) (n t : ℕ)
    (hn : 0 < n) (ht : 0 < t)
    (h : ∀ a ∈ l, 0 ≤ f a.count ∧ Datum.Close (g a) (f a.count))
    (test : verifySD l g n t = true) :
    |Real.sqrt (((l.map fun a => (a.mass : ℝ) * f a.count ^ 2).sum / n) -
      ((l.map fun a => (a.mass : ℝ) * f a.count).sum / n)^2) - (t:ℝ) / 100000| < 0.000005 := by
  simp only [verifySD,Bool.and_eq_true,decide_eq_true_eq] at test
  have one := SD.raw_bounds l f g h 1
  simp only [pow_one] at one
  have two := SD.raw_bounds l f g h 2
  have left := pow_le_pow_left₀ (Nat.cast_nonneg _) one.1 2
  have right := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans one.1) one.2 2
  have pn := Nat.cast_nonneg (α := ℝ) n
  apply SD.root_interval _ _ n t hn ht
  · have cmp : (((2*t-1 : ℕ) : ℝ) * 20000000000000 * n)^2 + (SD.high l g 1 : ℝ)^2 <
        (SD.low l g 2 : ℝ) * n := by exact_mod_cast test.1
    exact lt_of_le_of_lt (add_le_add_right right _)
      (lt_of_lt_of_le cmp (mul_le_mul_of_nonneg_right two.1 pn))
  · have cmp : (SD.high l g 2 : ℝ) * n <
        (((2*t+1 : ℕ) : ℝ) * 20000000000000 * n)^2 + (SD.low l g 1 : ℝ)^2 :=
      by exact_mod_cast test.2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right two.2 pn)
      (lt_of_lt_of_le cmp (add_le_add_right left _))

end QuartetBootstrap
