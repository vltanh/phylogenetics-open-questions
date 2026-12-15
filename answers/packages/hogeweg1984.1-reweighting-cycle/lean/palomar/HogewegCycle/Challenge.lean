module
public import HogewegCycle.Updates
public section

namespace HogewegCycleChallenge
open HogewegCycle Finset
open scoped Classical
theorem rankBound {m n : ℕ} (f : Fin m → Fin n) (h : StrictMono f) (i : Fin m) :
    i.val ≤ (f i).val := by
  sorry

theorem window {m n : ℕ} (f : Fin m → Fin n) (h : StrictMono f) (i : Fin m) :
    i.val ≤ (f i).val ∧ (f i).val + m ≤ i.val + n := by
  sorry

theorem guard_forces_alignment {L : ℕ} (v : ℕ) (variableSlots : Finset (Fin L))
    (score : Fin L → Fin L → ℚ) (gapCost : Matching L → ℚ)
    (guarded : GuardedScore v variableSlots score)
    (zero : gapCost (diagonal L) = 0)
    (positive : ∀ m, Ordered m → m ≠ diagonal L → 0 < gapCost m)
    {m : Matching L} (ordered : Ordered m) (different : m ≠ diagonal L) :
    alignmentScore score gapCost m < alignmentScore score gapCost (diagonal L) := by
  sorry

theorem lower {α : Type} [DecidableEq α] {l : List (Finset α)} {c : ℕ}
    (h : Completion l c) : ∃ s : Finset α, s.card ≤ c+1 ∧ hits s l := by
  sorry

theorem upper {α : Type} [DecidableEq α] {l : List (Finset α)} {c : ℕ}
    (h : Completion l c) (z : α) : c ≤ absent z l := by
  sorry

theorem localBound (x : List ℕ) (r : ℕ × ℕ) (p q : Pair) (w : ℕ)
    (bound : r.1 ≤ w ∧ w ≤ r.2) :
    (bestCase x r p q).2 + loadCount p x * w ≤
      (bestCase x r p q).1 + loadCount q x * w := by
  sorry

theorem totalBound (cols : List (List ℕ)) (r : List ℕ → ℕ × ℕ) (p q : Pair)
    (w : List ℕ → ℕ) (bound : ∀ x ∈ cols, (r x).1 ≤ w x ∧ w x ≤ (r x).2) :
    let t := cols.map fun x => bestCase x (r x) p q
    (t.map Prod.snd).sum + outcomeScore cols w p ≤ (t.map Prod.fst).sum + outcomeScore cols w q := by
  sorry

theorem keep {plan : Plan} {f : Forest} {p : Pair} (h : Admissible plan f p) :
    eligible plan f p = true := by
  sorry

theorem keepRun {plan : Plan} {f : Forest} {n : ℕ} (h : Run n plan f) :
    possible n plan f = true := by
  sorry

theorem strict_two_cycle :
    strictPath [] (singles 8) aPath = true ∧
    strictPath aPath (singles 8) bPath = true ∧
    strictPath bPath (singles 8) aPath = true := by
  sorry

theorem blocks : possible 5 [] (singles 8) = false := by
  sorry

theorem allOptimal : (guides 4).all accepted = true := by
  sorry

theorem no_unrooted_fixed_point : ¬ Run 5 [] (singles 8) := by
  sorry

theorem distinctSplits :
    showsSide 8 96 (sides bPath) = true ∧ showsSide 8 96 (sides aPath) = false := by
  sorry

theorem table :
    (List.range 25).all (fun g => strictAt g (singles 5) (nextPlan g)) = true := by
  sorry

theorem mismatch : (guides 4).all allOutcomes = true := by
  sorry

theorem unweighted :
    strictAt 25 (singles 5) abD = true ∧
    (progress dGuide).map (fun u => u.2.1) = [19] ∧
    strictAt 19 (singles 5) abC = true ∧
    (progress cGuide).map (fun u => u.2.1) = [5] ∧
    strictAt 5 (singles 5) abD = true ∧
    differs dGuide abC = true ∧ differs cGuide abD = true := by
  sorry

theorem noUnweighted (t : Guide) (ht : t ∈ guides 4) :
    (progress t) ≠ [] ∧ ∀ r ∈ progress t,
      r.2.2 = true ∧ strictAt r.2.1 (singles 5) (nextPlan r.2.1) = true ∧
      differs t (nextPlan r.2.1) = true := by
  sorry

theorem gapMargin {x y r z : ℝ} (openCost : 14/3 < x) (ext : 0 ≤ y)
    (raw : z ≤ if r = 2 then 9 else 14)
    (discrete : r = 2 ∨ 3 ≤ r) :
    z < r*x ∧ z - 5 < (r-1)*(x+y) := by
  sorry

theorem scoreMargin {d u v a b : ℝ} (small : |d| < 1/2)
    (margin : b + 1/2 ≤ a) (cu : 0 ≤ u ∧ u ≤ 1) (cv : 0 ≤ v ∧ v ≤ 1) :
    b - d*v < a - d*u := by
  sorry

end HogewegCycleChallenge
