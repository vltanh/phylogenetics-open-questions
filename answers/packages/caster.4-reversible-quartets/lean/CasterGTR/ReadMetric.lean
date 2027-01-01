module

public import CasterGTR.CoupledLaw
public import CasterGTR.Paths
import Mathlib.Tactic.FinCases

/-! # Recovering the unrooted quartet from its path lengths -/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Caster Wastral

namespace CasterGTR.History.Coupling

abbrev Paths := Leaves → Leaves → ℝ

def encode (g : Raw) : Paths :=
  fun i j => if i = j then 0 else distance g i j

def sumPair (D : Paths) (q : Fin 3) : ℝ :=
  D 0 (mate 0 q) + D (mate 0 (q+1)) (mate 0 (q+2))

def uniqueSplit (D : Paths) : Prop :=
  ∃ q, ∀ j, j ≠ q → sumPair D q < sumPair D j

theorem sumPair_m (q : Fin 3) : Measurable (fun D => sumPair D q) := by
  unfold sumPair
  fun_prop

theorem uniqueSplit_m : MeasurableSet {D | uniqueSplit D} := by
  simp only [uniqueSplit, Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iInter fun j => ?_
  by_cases h : j = q
  · subst j
    simp
  · simpa [h] using measurableSet_lt (sumPair_m q) (sumPair_m j)

def readSplit (D : Paths) : Fin 3 :=
  if sumPair D 0 < sumPair D 1 ∧ sumPair D 0 < sumPair D 2 then 0
  else if sumPair D 1 < sumPair D 2 then 1 else 2

def tip (D : Paths) (q : Fin 3) (i : Leaves) :=
  (D i (mate i q) + D i (mate i (q+1)) - D (mate i q) (mate i (q+1))) / 2

def decodeAt (D : Paths) (q : Fin 3) : Raw :=
  (q, tip D q, (sumPair D (q+1) - sumPair D q) / 2)

def decode (D : Paths) := decodeAt D (readSplit D)

theorem decode_m : Measurable decode := by
  have hq : Measurable readSplit :=
    Measurable.ite ((measurableSet_lt (sumPair_m 0) (sumPair_m 1)).inter
      (measurableSet_lt (sumPair_m 0) (sumPair_m 2))) measurable_const
      (Measurable.ite (measurableSet_lt (sumPair_m 1) (sumPair_m 2))
        measurable_const measurable_const)
  have hd (q : Fin 3) : Measurable (fun D => decodeAt D q) := by
    unfold decodeAt tip sumPair
    fun_prop
  exact measurable_from_prod_countable_right (f := fun p : Fin 3 × Paths => decodeAt p.2 p.1)
    hd |>.comp (hq.prodMk measurable_id)

private theorem pair_encode (q j : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    sumPair (encode (q,s,x)) j =
      s 0 + s 1 + s 2 + s 3 + if j = q then 0 else 2*x := by
  fin_cases q <;> fin_cases j <;> norm_num [sumPair, encode, distance, mate, Fin.reduceFinMk] <;> ring

theorem decodeAt_encode (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    decodeAt (encode (q,s,x)) q = (q,s,x) := by
  have ht : tip (encode (q,s,x)) q = s := by
    funext i
    fin_cases q <;> fin_cases i <;>
      norm_num [tip, encode, distance, mate, Fin.reduceFinMk] <;> ring
  have hn : q + 1 ≠ q := by fin_cases q <;> decide
  rw [decodeAt, ht, pair_encode, pair_encode, ite_eq_right hn, ite_eq_left rfl]
  congr 2
  ring

theorem min_pos (g : Raw) (hx : 0 < g.2.2) (j : Fin 3) (hj : j ≠ g.1) :
    sumPair (encode g) g.1 < sumPair (encode g) j := by
  rcases g with ⟨q,s,x⟩
  simp only [pair_encode, hj, ite_false, ite_true]
  linarith

theorem unique_pos (g : Raw) (hx : 0 < g.2.2) : uniqueSplit (encode g) :=
  ⟨g.1, min_pos g hx⟩

theorem decode_encode (g : Raw) (hx : 0 ≤ g.2.2) (hu : uniqueSplit (encode g)) :
    decode (encode g) = g := by
  rcases g with ⟨q,s,x⟩
  change 0 ≤ x at hx
  have hp : 0 < x := by
    rcases hx.eq_or_lt with h|h
    · subst x
      obtain ⟨i,hi⟩ := hu
      have hi' := hi (i+1) (by fin_cases i <;> decide)
      simp [pair_encode] at hi'
    · exact h
  have hq : readSplit (encode (q,s,x)) = q := by
    unfold readSplit
    simp only [pair_encode]
    fin_cases q <;> norm_num <;> assumption
  rw [decode, hq, decodeAt_encode]

end CasterGTR.History.Coupling
