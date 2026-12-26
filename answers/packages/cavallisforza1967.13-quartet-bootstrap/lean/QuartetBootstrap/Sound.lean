module
public import QuartetBootstrap.Ordering
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

namespace Datum

variable {a : Datum} {b : Bool}

structure Correct (a : Datum) (b : Bool) : Prop where
  choice : chosen (resampled b a.count) = a.pick
  select : selectMin (opposite (resampled b a.count)) = a.split
  rawBest_eq : a.pick.isSome → rawBest (resampled b a.count) = a.raw
  negative : a.disagrees → signedCentral (resampled b a.count) a.raw < 0
  nonneg : ∀ i, 0 ≤ fittedPendant b i a.count
  central : 0 ≤ selectedCentral b 2 a.count ∧ Close (if a.pick = some 2 then a.edge else 0) (selectedCentral b 2 a.count)

theorem star (h : a.valid b) (none : a.pick = .none) : Correct a b := by
  have eq := h
  simp only [valid,Bool.and_eq_true,none,Option.isSome_none,Bool.false_eq_true,
    ite_false,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h3⟩,h2⟩,h4⟩,_⟩ := eq.2
  let d := resampled b a.count
  have h0' : d 0 = 0 := by simp [d,rad_eq,h0]
  have h1' : d 1 = 0 := by simp [d,rad_eq,h1]
  have h3' : d 3 = 0 := by simp [d,rad_eq,h3]
  have h4' : d 4 = d 2 := by simp [d,rad_eq,h2]
  have h5' : d 5 = d 2 := by simp [d,rad_eq,h2,h4]
  have nn : 0 ≤ d 2 := by rw [show d 2 = _ by exact a.rad_eq b 2]; positivity
  have symm : opposite d 0 = opposite d 1 ∧ opposite d 1 = opposite d 2 := by
    simp [opposite,h0',h1',h3',h4',h5']
  have sel : selectMin (opposite d) = 0 := by simp [selectMin,symm.1,symm.2]
  have pick : chosen d = .none := ite_eq_left symm
  refine ⟨pick.trans none.symm,by rw [split,none]; exact sel,
    by simp [none],by simp [disagrees,none],?_,?_⟩
  · intro i
    change 0 ≤ pendant d (selectMin (opposite d)) i
    rw [sel]
    fin_cases i <;> norm_num [pendant,partner,rowTotal,pairDistance,first,second,
      Fin.sum_univ_succ,Fin.reduceFinMk,h0',h1',h3',h4',h5'] <;> linarith
  · have out : chosen (resampled b a.count) = .none := pick
    norm_num [selectedCentral,out,none,Close]

theorem sound (h : a.valid b) : Correct a b := by
  by_cases none : a.pick = .none
  · exact star h none
  have live := Option.isSome_iff_ne_none.mpr none
  have eq := h
  simp only [valid,Bool.and_eq_true,live,ite_true,Bool.or_eq_true,
    beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at eq
  obtain ⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩ := eq.2
  have ok := (parse h).2.1
  obtain ⟨sel,chosen'⟩ := pick_strict ok (fun i => t1 i (List.mem_finRange _))
  have pick : a.pick = some a.split := by
    unfold split
    cases e : a.pick
    · exact (none e).elim
    · rfl
  refine ⟨chosen'.trans pick.symm,sel,fun _ => pick_raw ok (fun i => t2 i (List.mem_finRange _)),
    ?_,?_,?_⟩
  · intro bad
    have ne : a.raw ≠ a.split := by simpa [disagrees,live] using bad
    have neg : (a.total : ℝ) + 6 < 3 * a.opp a.raw := by exact_mod_cast t4.resolve_left ne
    apply neg_of_mul_neg_right _ (show 0 ≤ 4 * scale by unfold scale; norm_num)
    linarith [(center_range ok a.raw).2]
  · intro i
    unfold fittedPendant
    dsimp only
    rw [sel]
    have pos : (4 : ℝ) ≤ a.tips i := by exact_mod_cast t3 i (List.mem_finRange _)
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * scale by unfold scale; norm_num)
    linarith [(tip_range h i).1]
  · by_cases two : a.split = 2
    · have min (i : Split) : opposite (resampled b a.count) a.split ≤ opposite (resampled b a.count) i := by
        rcases t1 i (List.mem_finRange _) with e|lt
        · rw [e]
        · have lt' : (a.opp a.split : ℝ)+2 < a.opp i := by exact_mod_cast lt
          apply (mul_le_mul_iff_right₀ scale_pos).mp
          exact le_trans (sums ok _).2 (le_trans lt'.le (sums ok _).1)
      rw [selectedCentral,← two]
      simp only [chosen',pick,ite_true]
      constructor
      · rw [signedCentral,Fin.sum_univ_three]
        linarith [min 0,min 1,min 2]
      · have e : (a.edge : ℝ) + 3 * a.opp a.split = a.total := by exact_mod_cast t5
        rw [Close,abs_le]
        constructor <;> linarith only [e,(center_range ok a.split).1,(center_range ok a.split).2]
    · norm_num [selectedCentral,chosen',pick,two,Close]

end Datum
end QuartetBootstrap
