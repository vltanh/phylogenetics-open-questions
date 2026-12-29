module

public import MigrationCounts.Counts

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D L : Type*} [DecidableEq D] [Fintype L] [DecidableEq L]

theorem compress_drop (z : Labels D L) (l : L) (i : Tag D) (h : z l = some i) :
    compress (Function.update z l none) = lose (compress z) i := by
  funext j
  have e : bucket (Function.update z l none) j = (bucket z j).erase l := by
    ext k
    by_cases hk : k = l
    · subst k
      simp [bucket]
    · simp [bucket, hk, Function.update_of_ne]
  unfold compress lose
  rw [e]
  split
  next hj =>
    subst j
    exact card_erase_of_mem (by simp [bucket, h])
  next hj =>
    rw [erase_eq_of_notMem (by simp [bucket, h, Ne.symm hj])]

theorem compress_add (z : Labels D L) (l : L) (i : Tag D) (h : z l = none) :
    compress (Function.update z l (some i)) = gain (compress z) i := by
  funext j
  by_cases hj : j = i
  · subst j
    have e : bucket (Function.update z l (some i)) i = insert l (bucket z i) := by
      ext k
      by_cases hk : k = l
      · subst k
        simp [bucket]
      · simp [bucket, hk, Function.update_of_ne]
    simp [gain, compress, e, card_insert_of_notMem (show l ∉ bucket z i by simp [bucket, h])]
  · have e : bucket (Function.update z l (some i)) j = bucket z j := by
      ext k
      by_cases hk : k = l
      · subst k
        simp [bucket, h, Ne.symm hj]
      · simp [bucket, hk, Function.update_of_ne]
    simp [gain, compress, hj, e]

theorem compress_move (z : Labels D L) (l : L) (i : Tag D) (h : z l = some i) (d : D) :
    compress (Function.update z l (some (d, i.2))) = move (compress z) i d := by
  rw [move, ← compress_drop z l i h, ← compress_add _ _ _ (Function.update_self l none z),
    Function.update_idem]

variable [Fintype D]

theorem lump_rate (R : Rates D) (z : Labels D L) :
    labelRate R z = intensity R (compress z) := by
  unfold labelRate intensity
  apply sum_congr rfl
  intro i _
  change _ = ((bucket z i).card : ℝ) * rowRate R (compress z) i
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro l hl
  simp only [rowRate, release, killed, compress, sum_const, card_erase_of_mem hl, nsmul_eq_mul]
  ring

theorem lump_step (R : Rates D) (c : ℝ) (f : Payoff D) (z : Labels D L) :
    labelStep R c (f ∘ compress) z = step R c f (compress z) := by
  unfold labelStep step
  simp only [lump_rate, Function.comp_apply]
  congr 2
  apply sum_congr rfl
  intro i _
  change _ = ((bucket z i).card : ℝ) * proposals R (compress z) i f
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro l hl
  have hz := (mem_filter.mp hl).2
  rw [compress_drop z l i hz, sum_const, card_erase_of_mem hl, nsmul_eq_mul]
  unfold proposals release
  have hm := compress_move z l i hz
  simp only [hm]
  change _ = (R.reset i + R.coal i.1 / 2 * (((bucket z i).card - 1 : ℕ) : ℝ)) * _ + _
  ring

theorem lump_chain (R : Rates D) (c : ℝ) (f : Payoff D) (k : ℕ) :
    (labelStep R c)^[k] (f ∘ compress (L := L)) = chain R c k f ∘ compress := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold chain at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext z
    exact lump_step R c _ z

theorem lump_epoch (R : Rates D) (c t : ℝ) (f : Payoff D) (z : Labels D L) :
    labelEpoch R c t (f ∘ compress) z = epoch R c t f (compress z) := by
  unfold labelEpoch epoch
  simp only [lump_chain, Function.comp_apply]

end MigrationCounts
