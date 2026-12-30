module

public import PairwiseAmbiguity.BinaryDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
private theorem alphabet_pos (x : Q) : (0 : ℝ) < Fintype.card Q := by
  exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩)

/-- `lem:channel` The equal-input channel has unit row sums. -/
theorem channel_row (s : ℝ) (x : Q) : ∑ y, channel s x y = 1 := by
  have hn := alphabet_pos x
  simp only [channel,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

/-- `lem:channel` Successive channels multiply fidelities. -/
theorem channel_compose (s t : ℝ) (x y : Q) :
    ∑ z, channel s x z * channel t z y = channel (s*t) x y := by
  have hn := alphabet_pos x
  simp only [channel,add_mul,mul_add,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte,mul_ite,mul_zero,sum_ite_eq',sum_const,card_univ,nsmul_eq_mul]
  split <;> field_simp <;> ring

/-- `lem:channel` Pair laws are affine in fidelity. -/
theorem pair_mixture (r u w : ℝ) (x y : Q) :
    pairLaw ((1-w)*r + w*u) x y = (1-w)*pairLaw r x y + w*pairLaw u x y := by
  unfold pairLaw channel
  split <;> ring

/-- `lem:channel` The mismatch probability scales the fidelity deficit. -/
theorem mismatch (s : ℝ) (x : Q) :
    ∑ y, (if x = y then 0 else channel s x y) = (1 - 1 / (Fintype.card Q : ℝ)) * (1 - s) := by
  have aux (y : Q) : (if x = y then 0 else channel s x y) =
      channel s x y - (if x = y then channel s x x else 0) := by
    by_cases h : x = y <;> simp [h]
  simp_rw [aux]
  rw [sum_sub_distrib,channel_row]
  simp [channel]
  ring

private theorem channel_pos (s : ℝ) (hs : 0 < s ∧ s < 1) (x y : Q) : 0 < channel s x y := by
  have hr := div_pos (sub_pos.mpr hs.2) (alphabet_pos x)
  unfold channel
  split
  · exact add_pos hs.1 hr
  simpa only [zero_add] using hr

/-- `lem:binary` The binary quartet formula by hidden states is normalized with full support. -/
theorem cfn_law (s : Split) (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    FullLaw (cfn s a b) := by
  constructor
  · intro x
    apply sum_pos _ univ_nonempty
    intro u _
    apply sum_pos _ univ_nonempty
    intro v _
    exact mul_pos (div_pos (channel_pos b ha.2 u v) (alphabet_pos u))
      (prod_pos fun i _ => channel_pos _ (ha.1 i) _ _)
  have inner (u v : Bool) :
      ∑ x : Pattern, pairLaw b u v * ∏ i, channel (a i) (if leftSide s i then u else v) (x i) =
        pairLaw b u v := by
    rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin 4 => Bool)
      (fun i y => channel (a i) (if leftSide s i then u else v) y)]
    simp only [channel_row,prod_const_one,mul_one]
  unfold cfn
  rw [sum_comm]
  have left (u : Bool) :
      ∑ x : Pattern, ∑ v : Bool, pairLaw b u v *
        ∏ i, channel (a i) (if leftSide s i then u else v) (x i) = (1 : ℝ)/2 := by
    rw [sum_comm]
    simp_rw [inner,pairLaw,← sum_div,channel_row]
    simp
  simp_rw [left]
  norm_num

end PairwiseAmbiguity
