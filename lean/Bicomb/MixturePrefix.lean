module

public import Bicomb.Mixture

@[expose] public noncomputable section
namespace Bicomb

open scoped Classical
open GroupElimination (pda_split split scale weight odd)

theorem marked_pda_four : SameThrough markedLaw pdaLaw 4 := by
  have child : SameThrough combLaw pdaLaw 3 := by
    apply comb_kernel.same_prefix pda_kernel comb_probability pda_probability
    intro i j hi hj hij
    rw [pda_split hi hj]
    have hi' : i ≤ 2 := by omega
    have hj' : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      norm_num [split,weight,scale,GroupElimination.comb,odd] at *
  have top (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hn : i+j ≤ 4) :
      markedSplit i j = split GroupElimination.pda i j := by
    rw [pda_split hi hj]
    have hi' : i ≤ 3 := by omega
    have hj' : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;>
      norm_num [markedSplit,split,weight,scale,GroupElimination.comb,odd,Nat.factorial] at *
  intro x hx hn t
  by_cases hb : Binary x t
  · cases hb with
    | leaf i => rw [leaf_mass marked_probability,leaf_mass pda_probability]
    | @node a b t u ht hu hd =>
      rw [Finset.card_union_of_disjoint hd] at hn
      have ha := positive_size ht
      have hb := positive_size hu
      rw [marked_hasChildren ht hu hd,pda_kernel ht hu hd,top _ _ ha hb hn,
        child _ (Shape.tips ht) (by omega),child _ (Shape.tips hu) (by omega)]
  · rw [(marked_probability _ hx).2.1 _ hb,(pda_probability _ hx).2.1 _ hb]

private theorem singleton_mass {p : Law} (hp : ProbabilityLaw p) {x c : Labels}
    (hc : c.card = 1) (hs : c ⊂ x) : mass p x (fun t => c ∈ t) = 1 := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  have hx := (Finset.singleton_nonempty i).mono hs.1
  refine (hp.mass_congr_binary hx ?_).trans (hp _ hx).2.2
  exact fun t ht => iff_true_intro (binary_singleton ht (Finset.singleton_subset_iff.mp hs.1))

theorem mixture_through_six {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : b+d=1) :
    GroupsThrough (mixture 0 b d 0 0) 6 := by
  intro x c hn hc hcx
  obtain ⟨hm,em⟩ := marked_elimination x c hc hcx
  obtain ⟨hu,eu⟩ := pda_elimination x c hc hcx
  constructor
  · rw [mass_mixture]
    simp only [zero_mul,zero_add,add_zero]
    rcases lt_or_eq_of_le hb with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg hd hu.le)
    · rwa [← h,show d = 1 by linarith,zero_mul,zero_add,one_mul]
  · intro t
    rw [mass_mixture,em,eu,mass_mixture,mixture]
    simp only [zero_mul,zero_add,add_zero]
    by_cases h : c.card = 1
    · rw [singleton_mass marked_probability h hcx,singleton_mass pda_probability h hcx,
        mul_one,mul_one,hs,one_mul,one_mul,one_mul]
    · have n := Finset.card_pos.mpr hc
      have m := Finset.card_sdiff_of_subset hcx.1
      rw [marked_pda_four _ (Finset.sdiff_nonempty.mpr hcx.2) (by omega)]
      rw [← add_mul b d,hs,one_mul]
      ring

end Bicomb
