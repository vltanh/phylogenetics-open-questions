module
public import StarRefinement.PairWords
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem ordered_pair_sum (f : Fin k → Fin k → ℝ) (symm : ∀ i j, f i j = f j i)
    (diag : ∀ i, f i i = 0) :
    (∑ i,∑ j,f i j) = 2*(∑ i,∑ j,if i < j then f i j else 0) := by
  have reverse : (∑ i,∑ j,if j < i then f i j else 0) = ∑ i,∑ j,if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symm j i]
  have point (i j : Fin k) : f i j = (if i < j then f i j else 0)+(if j < i then f i j else 0) := by
    by_cases h : i < j
    · simp [h,show ¬j < i by omega]
    · by_cases g : j < i
      · simp [h,g]
      · have eq : i = j := by omega
        subst j
        simp [diag]
  calc
    _ = ∑ i,∑ j,((if i < j then f i j else 0)+(if j < i then f i j else 0)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => point i j))
    _ = _ := by simp only [Finset.sum_add_distrib,reverse];ring

theorem sum_off_diagonal (r : ℝ) (i : Fin k) :
    (∑ j,if i ≠ j then r else 0) = ((k:ℝ)-1)*r := by
  have total : (∑ j,if i ≠ j then r else 0)+r = (k:ℝ)*r := by
    calc
      _ = ∑ j,((if i ≠ j then r else 0)+(if i = j then r else 0)) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ _j : Fin k,r := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases eq : i = j <;> simp [eq]
      _ = _ := by simp
  linarith

theorem column_star_bound (d : Price α) (hd : metric d) (q : Col α k) (c : Fin k) :
    priceColumn d (fun _ => 1) q ≤ ((k:ℝ)-1)*∑ i,d (q c) (q i) := by
  have total := ordered_pair_sum (fun i j => d (q i) (q j))
    (fun i j => hd.1.2.1 (q i) (q j)) (fun i => hd.1.2.2 (q i))
  have upper : (∑ i,∑ j,d (q i) (q j)) ≤
      ∑ i,∑ j,if i ≠ j then d (q i) (q c)+d (q c) (q j) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases eq : i = j
    · subst j; simp [hd.1.2.2]
    · simp only [if_pos eq]
      exact hd.2.1 (q i) (q c) (q j)
  have split (i j : Fin k) :
      (if i ≠ j then d (q i) (q c)+d (q c) (q j) else 0) =
      (if i ≠ j then d (q i) (q c) else 0)+(if i ≠ j then d (q c) (q j) else 0) := by
    split <;> ring
  have reverse : (∑ i,∑ j,if i ≠ j then d (q c) (q j) else 0) =
      ∑ j,((k:ℝ)-1)*d (q c) (q j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [ne_comm] using sum_off_diagonal (d (q c) (q j)) j
  have first : (∑ i,∑ j,if i ≠ j then d (q i) (q c) else 0) =
      ∑ i,((k:ℝ)-1)*d (q c) (q i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_off_diagonal,hd.1.2.1 (q i) (q c)]
  have sumUpper : (∑ i,∑ j,if i ≠ j then d (q i) (q c)+d (q c) (q j) else 0) =
      2*(((k:ℝ)-1)*∑ i,d (q c) (q i)) := by
    simp_rw [split]
    simp only [Finset.sum_add_distrib,first,reverse]
    rw [← Finset.mul_sum]
    ring
  rw [sumUpper] at upper
  have price : (∑ i,∑ j,if i < j then d (q i) (q j) else 0) = priceColumn d (fun _ => 1) q := by
    simp [priceColumn]
  rw [price] at total
  linarith

theorem cost_star_bound (d : Price α) (hd : metric d) (A : Aln α k) (c : Fin k) :
    cost d (fun _ => 1) A ≤ ((k:ℝ)-1)*∑ i,pairCost d (proj A c i) := by
  induction A with
  | nil => simp [cost,pairCost,proj]
  | cons q A ih =>
    have steps (i : Fin k) : pairCost d (proj (q::A) c i) = d (q c) (q i)+pairCost d (proj A c i) := by
      rw [pairCost_proj d hd.1,pairCost_proj d hd.1]
      simp
    have head := column_star_bound d hd q c
    simp_rw [steps]
    rw [Finset.sum_add_distrib,mul_add]
    simpa only [cost,List.map_cons,List.sum_cons] using add_le_add head ih

theorem cost_pair_sum (d : Price α) (hd : good d) (A : Aln α k) :
    cost d (fun _ => 1) A = ∑ i,∑ j,if i < j then pairCost d (proj A i j) else 0 := by
  induction A with
  | nil => simp [cost,pairCost,proj]
  | cons q A ih =>
    have steps (i j : Fin k) : pairCost d (proj (q::A) i j) = d (q i) (q j)+pairCost d (proj A i j) := by
      rw [pairCost_proj d hd,pairCost_proj d hd]
      simp
    simp only [cost,List.map_cons,List.sum_cons]
    change priceColumn d (fun _ => 1) q+cost d (fun _ => 1) A = _
    rw [ih]
    simp only [priceColumn,Nat.cast_one,one_mul,mul_one]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [steps]
    split <;> ring

end StarRefinement
