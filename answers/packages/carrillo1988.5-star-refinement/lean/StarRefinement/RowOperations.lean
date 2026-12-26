module
public import StarRefinement.MetricColumns
public import StarRefinement.Blocks
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

def compact (A : Aln α k) : Aln α k := A.filter (fun q => decide (∃ i,(q i).isSome))
def mapRows (A : Aln α k) (r : Fin h → Fin k) : Aln α h := A.map (fun q i => q (r i))

theorem dead_column (q : Col α k) (dead : ¬∃ i,(q i).isSome) : ∀ i,q i = none := by
  intro i
  cases eq : q i with
  | none => rfl
  | some x => exact False.elim (dead ⟨i,by simp [eq]⟩)

theorem compact_clean (A : Aln α k) : clean (compact A) := by
  intro q hq
  exact of_decide_eq_true (List.mem_filter.mp hq).2

theorem compact_word (A : Aln α k) (i : Fin k) : word (compact A) i = word A i := by
  unfold word compact
  rw [List.filterMap_filter]
  apply List.filterMap_congr
  intro q hq
  by_cases live : ∃ i,(q i).isSome
  · simp [live]
  · simp [live,dead_column q live i]

theorem dead_price (d : Price α) (hd : good d) (b : Fin k → Nat) (q : Col α k)
    (dead : ∀ i,q i = none) : priceColumn d b q = 0 := by
  simp [priceColumn,dead,hd.2.2 none]

theorem compact_cost (d : Price α) (hd : good d) (b : Fin k → Nat) (A : Aln α k) :
    cost d b (compact A) = cost d b A := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    by_cases live : ∃ i,(q i).isSome
    · simpa only [compact,List.filter_cons,decide_eq_true live,ite_true,cost,List.map_cons,List.sum_cons] using
        congrArg (fun z => priceColumn d b q+z) ih
    · have zero := dead_price d hd b q (dead_column q live)
      simpa only [compact,List.filter_cons,decide_eq_false live,Bool.false_eq_true,ite_false,cost,List.map_cons,List.sum_cons,zero,zero_add] using ih

theorem mapRows_word (A : Aln α k) (r : Fin h → Fin k) (i : Fin h) :
    word (mapRows A r) i = word A (r i) := by simp [mapRows,word,List.filterMap_map,Function.comp_def]

theorem cost_weighted_pair_sum (d : Price α) (hd : good d) (b : Fin k → Nat) (A : Aln α k) :
    cost d b A = ∑ i,∑ j,if i < j then (b i:ℝ)*b j*pairCost d (proj A i j) else 0 := by
  induction A with
  | nil => simp [cost,pairCost,proj]
  | cons q A ih =>
    have steps (i j : Fin k) : pairCost d (proj (q::A) i j) = d (q i) (q j)+pairCost d (proj A i j) := by
      rw [pairCost_proj d hd,pairCost_proj d hd]
      simp
    simp only [cost,List.map_cons,List.sum_cons]
    change priceColumn d b q+cost d b A = _
    rw [ih]
    simp only [priceColumn]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [steps]
    split <;> ring

theorem mapRows_pairCost (d : Price α) (hd : good d) (A : Aln α k) (r : Fin h → Fin k) (a b : Fin h) :
    pairCost d (proj (mapRows A r) a b) = pairCost d (proj A (r a) (r b)) := by
  rw [pairCost_proj d hd,pairCost_proj d hd]
  simp [mapRows,List.map_map,Function.comp_def]

theorem word_gap_sum (d : Price α) (hd : good d) (A : Aln α k) (i : Fin k) :
    (A.map (fun q => d (q i) none)).sum = ((word A i).map (fun x => d (some x) none)).sum := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    cases eq : q i <;> simp_all [word,hd.2.2 none]

end StarRefinement
