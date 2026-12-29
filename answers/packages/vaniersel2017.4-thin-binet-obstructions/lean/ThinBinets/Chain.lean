module

public import ThinBinets.Coarse
public import ThinBinets.Moment

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {n : ℕ}

theorem grid_count (n i : ℕ) :
    FieldSize (Fin n → Board (4^i*4) × Board (4^i)) ≤ Real.exp ((8*(i:ℝ)+4)*n) := by
  have c : ((4:ℝ)^i*4 * (4^i*4) * (4^i*4^i))^n = 2^((8*i+4)*n) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul (2:ℝ) 2 i, pow_mul (2:ℝ) (8*i+4), pow_add]
    ring
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) ((8*i+4)*n)
  rw [← Real.exp_natCast_mul, mul_one] at e
  push_cast at e
  simp only [FieldSize,Board,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact c.le.trans e

theorem chain_cost (hn : 0 < n) (i : ℕ) :
    FieldSize (Fin n → Board (4^i*4) × Board (4^i)) *
      Real.exp ((2*2^i/Real.sqrt n)^2 / 2 * (4*(n:ℝ)^2 / ↑(4^i : ℕ))) ≤
      Real.exp (2*2^i/Real.sqrt n * ((4*(i:ℝ)+6)*n*Real.sqrt n/2^i)) := by
  have e : ((4^i : ℕ):ℝ) = ((2:ℝ)^i)^2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (grid_count n i) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,e,Real.exp_le_exp]
  have s := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have r : 0 < Real.sqrt (n:ℝ) := by positivity
  field_simp
  rw [s]
  exact le_of_eq (by ring)

/-- `lem:increment` Even a plan chosen after seeing the word has small average gain from a finer grid. -/
theorem mean_increment (hn : 0 < n) (i : ℕ)
    {t : Word (Pair n) → Plan (Fin n)} {f g : Word (Pair n) → Fin n → ℕ}
    (h : ∀ w, Represents (t w) (f w) (g w)) :
    (∑ w, deltaScore (rankWord (4^i*4) (f w) (g w)) (rankWord (4^i) (f w) (g w)) w) ≤
    FieldSize (Word (Pair n)) * ((4*(i:ℝ)+6)*n*Real.sqrt n/2^i) := by
  let point (k : ℕ) (hk : 0 < k) (w : Word (Pair n)) (x : Fin n) : Board k :=
      (⟨block k (f w) x,block_lt hk _ _⟩,⟨block k (g w) x,block_lt hk _ _⟩)
  let c (w : Word (Pair n)) (x : Fin n) :=
    (point (4^i*4) (by positivity) w x,point (4^i) (by positivity) w x)
  apply selected_jump c _ _ _ (by positivity) (fun w => adjacent (h w) (by positivity))
    (chain_cost hn i)
  intro u v e
  constructor
  · change (fun p : Pair n => classify (c u p.val.1).1 (c u p.val.2).1) =
      (fun p : Pair n => classify (c v p.val.1).1 (c v p.val.2).1)
    rw [e]
  change (fun p : Pair n => classify (c u p.val.1).2 (c u p.val.2).2) =
    (fun p : Pair n => classify (c v p.val.1).2 (c v p.val.2).2)
  rw [e]

theorem chain_bound (hn : 0 < n)
    {t : Word (Pair n) → Plan (Fin n)} {f g : Word (Pair n) → Fin n → ℕ}
    (h : ∀ w, Represents (t w) (f w) (g w)) (i : ℕ) :
    (∑ w, (agreement w (rankWord (4^i) (f w) (g w)) : ℝ)) ≤
      FieldSize (Word (Pair n)) *
        (FieldSize (Pair n) / 3 + (20 - (8*i + 20)/2^i) * n * Real.sqrt n) := by
  induction i with
  | zero =>
    simp only [pow_zero,rank_one,zero_average]
    norm_num
  | succ i ih =>
    rw [pow_succ]
    have e := mean_increment hn i h
    simp only [deltaScore,sum_sub_distrib] at e
    refine (sub_le_iff_le_add.mp e).trans ((add_le_add le_rfl ih).trans_eq ?_)
    rw [pow_succ]
    push_cast
    field_simp
    ring

/-- `thm:rate` On some complete thin input every split plan has excess agreement at most twenty times the taxon count to the power three halves. -/
theorem third_rate (hn : 0 < n) :
    ∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ FieldSize (Pair n) / 3 + 20*n*Real.sqrt n := by
  by_contra! no
  choose t more using no
  choose f g h using fun w => orders (t w)
  have e := chain_bound hn h n
  have p (w) : rankWord (4^n) (f w) (g w) = planWord (t w) :=
    rank_full (h w) (Nat.lt_pow_self (by decide))
  simp only [p] at e
  have m : FieldSize (Pair n)/3 + (20 - (8*(n:ℝ)+20)/2^n) * n * Real.sqrt n ≤
      FieldSize (Pair n)/3 + 20*n*Real.sqrt n := by
    have l : (0:ℝ) ≤ (8*(n:ℝ)+20)/2^n := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self _ l) (by positivity)) (by positivity))
  have sum := sum_lt_sum_of_nonempty (univ_nonempty (α:=Word (Pair n))) fun w _ =>
    lt_of_le_of_lt m (more w)
  rw [sum_const,card_univ,nsmul_eq_mul] at sum
  exact (not_lt_of_ge e) sum

end
end ThinBinets
