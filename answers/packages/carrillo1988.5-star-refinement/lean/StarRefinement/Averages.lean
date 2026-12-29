module
public import StarRefinement.Defs
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

def finiteAverage {ι : Type*} [Fintype ι] (f : ι → ℝ) := (∑ i,f i)/(Fintype.card ι:ℝ)

theorem average_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : ι → ℝ) (g : κ → ℝ)
    (same : ∀ i,f i = g (e i)) : finiteAverage f = finiteAverage g := by
  unfold finiteAverage
  rw [Fintype.card_congr e,Fintype.sum_equiv e f g same]

theorem average_product {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    finiteAverage f = finiteAverage (fun i => finiteAverage (fun j => f (i,j))) := by
  unfold finiteAverage
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← Finset.sum_div,div_mul_eq_div_div_swap]

theorem average_const {ι : Type*} [Fintype ι] [Nonempty ι] (r : ℝ) :
    finiteAverage (fun _ : ι => r) = r := by
  have nonzero : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [finiteAverage,nonzero]

theorem average_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    finiteAverage (fun i => ∑ j,f i j) = ∑ j,finiteAverage (fun i => f i j) := by
  unfold finiteAverage
  rw [Finset.sum_comm,Finset.sum_div]

theorem average_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    finiteAverage (fun i => f i+g i) = finiteAverage f+finiteAverage g := by
  simp only [finiteAverage,Finset.sum_add_distrib,add_div]

theorem average_mul {ι : Type*} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    finiteAverage (fun i => r*f i) = r*finiteAverage f := by
  simp only [finiteAverage,← Finset.mul_sum]
  ring

theorem average_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Type*) [∀ i,Fintype (β i)]
    [∀ i,Nonempty (β i)] (a : ι) (f : β a → ℝ) :
    finiteAverage (fun r : ∀ i,β i => f (r a)) = finiteAverage f := by
  classical
  have split := average_equiv (Equiv.piSplitAt a β) (fun r => f (r a)) (fun r => f r.1) (fun _ => rfl)
  rw [split,average_product]
  simp only [average_const]

theorem average_two_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Type*) [∀ i,Fintype (β i)]
    [∀ i,Nonempty (β i)] (a b : ι) (different : a ≠ b) (f : β a → β b → ℝ) :
    finiteAverage (fun r : ∀ i,β i => f (r a) (r b)) =
      finiteAverage (fun x => finiteAverage (fun y => f x y)) := by
  classical
  let ib : {j : ι // j ≠ a} := ⟨b,different.symm⟩
  have split := average_equiv (Equiv.piSplitAt a β) (fun r => f (r a) (r b))
    (fun r => f r.1 (r.2 ib)) (fun _ => rfl)
  rw [split,average_product]
  congr 1
  funext x
  exact average_coordinate (fun j : {j : ι // j ≠ a} => β j.val) ib (fun y => f x y)

theorem card_mul_average {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (Fintype.card ι:ℝ)*finiteAverage f = ∑ i,f i := by
  have nonzero : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold finiteAverage
  field_simp

theorem exists_le_average {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (r : ℝ)
    (bound : finiteAverage f ≤ r) : ∃ i,f i ≤ r := by
  have cardpos : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have sumBound := mul_le_mul_of_nonneg_left bound cardpos.le
  rw [card_mul_average] at sumBound
  have sumBound : (∑ i,f i) ≤ ∑ _i : ι,r := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using sumBound
  obtain ⟨i,hi,le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty sumBound
  exact ⟨i,le⟩

end StarRefinement
