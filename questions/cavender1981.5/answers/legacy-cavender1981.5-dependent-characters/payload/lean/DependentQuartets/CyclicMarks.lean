module
public import DependentQuartets.FiniteLaw
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem fin_count_lt (b d : ℕ) (hd : d ≤ b) :
    ((Finset.univ : Finset (Fin b)).filter (fun i => i.val < d)).card = d := by
  have image : (((Finset.univ : Finset (Fin b)).filter (fun i => i.val < d)).image Fin.val) =
      Finset.range d := by
    ext n
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro h
      have hn := Finset.mem_range.mp h
      exact Finset.mem_image.mpr ⟨⟨n,by omega⟩,by simp [hn],rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective,image,Finset.card_range]

def cyclicMark (b d : ℕ) [NeZero b] (r i : Fin b) : Bool := decide (((Equiv.addRight r) i).val < d)

theorem cyclic_count (b d : ℕ) [NeZero b] (hd : d ≤ b) (r : Fin b) :
    (∑ i : Fin b, if cyclicMark b d r i then (1:ℝ) else 0) = d := by
  have eq := Equiv.sum_comp (Equiv.addRight r) (fun j : Fin b => if j.val < d then (1:ℝ) else 0)
  have base : (∑ j : Fin b, if j.val < d then (1:ℝ) else 0) = d := by
    simp only [Finset.sum_boole]
    exact_mod_cast fin_count_lt b d hd
  simpa only [cyclicMark,decide_eq_true_eq] using eq.trans base

theorem cyclic_marginal (b d : ℕ) [NeZero b] (hd : d ≤ b) (i : Fin b) :
    (∑ r : Fin b, if cyclicMark b d r i then (1:ℝ) else 0) = d := by
  have eq := Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin b => if j.val < d then (1:ℝ) else 0)
  have base : (∑ j : Fin b, if j.val < d then (1:ℝ) else 0) = d := by
    simp only [Finset.sum_boole]
    exact_mod_cast fin_count_lt b d hd
  have commute (r : Fin b) : (Equiv.addRight r) i = (Equiv.addLeft i) r := by simp
  simpa only [cyclicMark,commute,decide_eq_true_eq] using eq.trans base

end DependentQuartets
