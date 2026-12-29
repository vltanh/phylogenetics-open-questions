module

public import ThinBinets.ChainData
public import ThinBinets.Blocks

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {n k : ℕ} {t : Plan (Fin n)} {f g : Fin n → ℕ}

theorem rank_one (f g : Fin n → ℕ) : rankWord 1 f g = 0 := by
  funext i
  have z (f : Fin n → ℕ) (x : Fin n) : block 1 f x = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (block_lt (by decide) f x))
  simp [rankWord,flat,z,comparePair]

theorem rank_full (h : Represents t f g) (hk : n < k) :
    rankWord k f g = planWord t := by
  funext i
  have e (f : Fin n → ℕ) (hf : Injective f) : block k f i.val.1 ≠ block k f i.val.2 := by
    simp only [block,Fintype.card_fin,Nat.div_eq_of_lt hk,zero_add,Nat.div_one]
    exact (rank_injective hf).ne (ne_of_lt i.property)
  exact flat_ok h (e f h.1) (e g h.2.1)

theorem coarse_distance (h : Represents t f g) (hk : 0 < k) :
    separation (rankWord k f g) (planWord t) ≤ 2 * (n:ℝ)^2 / k := by
  let C (i : Fin n × Fin n) := collision k f i.1 i.2 + collision k g i.1 i.2
  have total : (∑ i, C i) ≤ 2 * (n:ℝ)^2 / k := by
    rw [Fintype.sum_prod_type]
    simp only [C,sum_add_distrib]
    apply (add_le_add (total_collision h.1 hk) (total_collision h.2.1 hk)).trans_eq
    simp only [loss,Fintype.card_fin]
    ring
  refine le_trans ?_ total
  unfold separation
  refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (subset_univ _)
    (fun i _ => ?_) (fun i _ _ => ?_)
  · have ne := ne_of_lt i.property
    by_cases a : block k f i.val.1 = block k f i.val.2
    · simp [C,collision,a,ne]
      split_ifs <;> norm_num
    by_cases b : block k g i.val.1 = block k g i.val.2
    · simp [C,collision,a,b,ne]
      split_ifs <;> norm_num
    simp [C,collision,a,b,rankWord,planWord,flat_ok h a b]
  simp only [C,collision]
  split_ifs <;> norm_num

/-- `lem:adjacent` Successive rank grids disagree on at most four times the coarse collision budget. -/
theorem adjacent (h : Represents t f g) (hk : 0 < k) :
    separation (rankWord (k*4) f g) (rankWord k f g) ≤ 4 * (n:ℝ)^2 / k := by
  have e : separation (rankWord (k*4) f g) (rankWord k f g) ≤
      separation (rankWord (k*4) f g) (planWord t) + separation (rankWord k f g) (planWord t) := by
    unfold separation
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs <;> norm_num
    grind
  refine e.trans ((add_le_add (coarse_distance h (show 0 < k*4 by omega))
    (coarse_distance h hk)).trans ?_)
  push_cast
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

end
end ThinBinets
