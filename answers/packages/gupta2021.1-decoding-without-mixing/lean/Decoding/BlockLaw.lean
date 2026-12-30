module
public import Decoding.Exact

@[expose] public noncomputable section

namespace Decoding
open Modes

private lemma one_mean (z : Bool) (zs : List Bool) (f : List Bool → ℝ) :
    mean (oneBlock (z :: zs)) f =
      matchProb z * mean (oneBlock zs) (fun xs => f (true :: xs)) +
      (1-matchProb z) * mean (oneBlock zs) (fun xs => f (false :: xs)) := by
  simp only [oneBlock,mean_bind,mean_atom,mean_bernoulli]

private lemma one_le (zs : List Bool) (f g : List Bool → ℝ)
    (h : ∀ xs, xs.length = zs.length → f xs ≤ g xs) :
    mean (oneBlock zs) f ≤ mean (oneBlock zs) g := by
  induction zs generalizing f g with
  | nil => simp only [oneBlock,mean_atom]; exact h [] rfl
  | cons z zs ih =>
    rw [one_mean, one_mean]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx => h (true :: xs) (by simp [hx])))
        (by cases z <;> norm_num [matchProb]))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx => h (false :: xs) (by simp [hx])))
        (by cases z <;> norm_num [matchProb]))

private lemma one_const (zs : List Bool) (r : ℝ) : mean (oneBlock zs) (fun _ => r) = r := by
  induction zs with
  | nil => simp [oneBlock,mean_atom]
  | cons z zs ih => rw [one_mean,ih]; ring

theorem blockWinTail (zs : List Bool) :
    blockWin zs = blockTail zs (zs.length / 2 + 1) := by
  unfold blockWin blockTail mass
  apply le_antisymm <;> apply one_le <;> intro xs h <;> split_ifs <;> norm_num <;> omega

theorem blockTailBase (k : ℕ) : blockTail [] k = if k = 0 then 1 else 0 := by
  simp [blockTail,oneBlock,mass,mean_atom]

theorem blockTailStep (z : Bool) (zs : List Bool) (k : ℕ) :
    blockTail (z :: zs) k = matchProb z * blockTail zs (k-1) +
      (1-matchProb z) * blockTail zs k := by
  unfold blockTail mass
  rw [one_mean]
  congr 2
  congr 1
  funext xs
  simp only [List.filter_cons,id_eq,ite_true,List.length_cons]
  split_ifs <;> first | rfl | omega

private lemma tail_nonneg (zs : List Bool) (k : ℕ) : 0 ≤ blockTail zs k := by
  unfold blockTail mass
  conv_lhs => rw [← one_const zs 0]
  apply one_le
  intro xs _
  split <;> norm_num

private lemma tail_mono (zs : List Bool) (i j : ℕ) (h : i ≤ j) :
    blockTail zs j ≤ blockTail zs i := by
  unfold blockTail mass
  apply one_le
  intro xs _
  split_ifs <;> norm_num
  omega

private lemma worst_tail (zs : List Bool) (k : ℕ) :
    blockTail (List.replicate zs.length true) k ≤ blockTail zs k := by
  induction zs generalizing k with
  | nil => simp
  | cons z zs ih =>
    rw [List.length_cons, List.replicate_succ, blockTailStep, blockTailStep]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k-1)) (by norm_num [matchProb]))
      (mul_le_mul_of_nonneg_left (ih k) (by norm_num [matchProb]))).trans ?_
    have h := tail_mono zs (k-1) k (Nat.sub_le k 1)
    cases z <;> norm_num [matchProb]
    linarith

/-- The least favorable fixed history stays in the lower match mode. -/
theorem worstHistory (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    (blockWin (List.replicate zs.length true))^b ≤ mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  rw [exactSuccess b zs blocks, blockWinTail, blockWinTail, List.length_replicate]
  exact pow_le_pow_left₀ (tail_nonneg _ _) (worst_tail _ _) _

private def lossTilt (r : ℝ) (x : List Bool) :=
  r ^ x.length / r ^ (2 * (x.filter id).length)

private lemma one_linear (zs : List Bool) (a b : ℝ) (f : List Bool → ℝ) :
    mean (oneBlock zs) (fun xs => a + b * f xs) = a + b * mean (oneBlock zs) f := by
  induction zs generalizing f with
  | nil => simp [oneBlock,mean_atom]
  | cons z zs ih =>
    rw [one_mean,one_mean]
    rw [ih (fun xs => f (true :: xs)), ih (fun xs => f (false :: xs))]
    ring

private lemma tilt_mean (r : ℝ) (hr : 1 ≤ r) (zs : List Bool) :
    mean (oneBlock zs) (lossTilt r) =
      (zs.map (fun z => matchProb z/r + (1-matchProb z)*r)).prod := by
  have hr0 := zero_lt_one.trans_le hr
  have ht : (fun xs => lossTilt r (true :: xs)) = fun xs => 0 + (1/r) * lossTilt r xs := by
    funext xs
    simp [lossTilt,mul_add,pow_succ]
    field_simp
  have hf : (fun xs => lossTilt r (false :: xs)) = fun xs => 0 + r * lossTilt r xs := by
    funext xs
    simp [lossTilt,pow_succ]
    ring
  induction zs with
  | nil => simp [oneBlock,mean_atom,lossTilt]
  | cons z zs ih =>
    rw [one_mean, ht, hf, one_linear, one_linear, ih, List.map_cons,List.prod_cons]
    ring

theorem historyTilt (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) (r : ℝ) (hr : 1 ≤ r) :
    1 - (b:ℝ) * (zs.map (fun z => matchProb z/r + (1-matchProb z)*r)).prod ≤
      mass (fixedTrace b zs) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin b => true)
        IsDecoder (blockRows b) trace B ∧
        ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  rw [exactSuccess b zs blocks, ← tilt_mean _ hr]
  have h : 1 - mean (oneBlock zs) (lossTilt r) ≤ blockWin zs := by
    rw [sub_eq_add_neg, ← neg_one_mul, ← one_linear]
    unfold blockWin mass
    apply one_le
    intro xs _
    have hr0 := zero_lt_one.trans_le hr
    simp only [lossTilt]
    split
    · linarith only [show 0 ≤ r ^ xs.length / r ^ (2 * (xs.filter id).length) by positivity]
    · rename_i h
      have le := pow_le_pow_right₀ hr (le_of_not_gt h)
      have := (one_le_div (by positivity)).mpr le
      linarith
  have nn : 0 ≤ blockWin zs := by rw [blockWinTail]; exact tail_nonneg _ _
  have bern := one_add_mul_le_pow (by linarith only [nn] : -2 ≤ blockWin zs - 1) b
  rw [show 1 + (blockWin zs - 1) = blockWin zs by ring] at bern
  linarith only [bern, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) b)]

theorem pulseModesIndex (s : ℕ) : (pulseModes s).length = 20*s ∧
    ∀ i (h : i < (pulseModes s).length), (pulseModes s)[i] = pulse s i := by
  constructor
  · simp [pulseModes]
    omega
  intro i h
  simp only [pulseModes, List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate, pulse]
  split_ifs <;> simp_all <;> omega

/-- Equal time in the two modes yields a stronger conditional guarantee. -/
theorem pulseSuccess (b s : ℕ) (blocks : 1 ≤ b) :
    1 - (b:ℝ) * (143/200 : ℝ)^(10*s) ≤
      mass (fixedTrace b (pulseModes s)) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin b => true)
        IsDecoder (blockRows b) trace B ∧
        ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  have h := historyTilt b (pulseModes s) blocks 2 (by norm_num)
  simp only [pulseModes,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate] at h
  refine le_trans ?_ h
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_right_comm, ← pow_add, show 5*s+5*s = 10*s by omega, ← mul_pow]
  norm_num [matchProb]

theorem finitePulseSuccess :
    (99999/100000 : ℝ) <
      mass (fixedTrace 900 (pulseModes 6)) (fun bits =>
        let trace := bits.map asAlignment
        let B := asAlignment (fun _ : Fin 900 => true)
        IsDecoder (blockRows 900) trace B ∧
        ∀ A, IsDecoder (blockRows 900) trace A → mismatch A B = 0) := by
  apply lt_of_lt_of_le _ (pulseSuccess 900 6 (by decide))
  norm_num

/-- A uniform bound conditional on any given mode trajectory. -/
theorem conditionalSuccess (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    1 - (b : ℝ) * (4801/4900 : ℝ)^zs.length ≤ mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  refine le_trans ?_ (worstHistory b zs blocks)
  have h := historyTilt b (List.replicate zs.length true) blocks (60/49) (by norm_num)
  rw [exactSuccess _ _ blocks, List.map_replicate, List.prod_replicate] at h
  norm_num only [matchProb, ite_true] at h ⊢
  exact h

end Decoding
