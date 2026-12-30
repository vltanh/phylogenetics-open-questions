module

public import ReconciliationUncertainty.Factor
public import ReconciliationUncertainty.Merge

@[expose] public noncomputable section

namespace ReconciliationUncertainty
open ReconciliationUncertainty.Tree

theorem optimal_decision {α β : Type} [DecidableEq β] (P : Law α) (σ : α → β)
    (C : Finset β) (stem : Bool) (d l : ℝ) (allow : Finset β → Finset β → Prop)
    (hα : ∀ p ∈ P, (leaves p.2).Nodup)
    (cov : ∀ p ∈ P, support (project σ p.2) ⊆ C)
    (F : Finset β → ℝ) (base : ∀ x, F {x} = 0)
    (step : ∀ X Y, allow X Y → F (X ∪ Y) ≤ F X + F Y +
      splitWeight (P.map fun p => (p.1, project σ p.2)) stem d l X Y)
    (S : Tree β) (hs : admissible allow C S)
    (tight : ∀ p ∈ localSplits S, F (p.1 ∪ p.2) = F p.1 + F p.2 +
      splitWeight (P.map fun t => (t.1, project σ t.2)) stem d l p.1 p.2)
    (T : Tree β) (ht : admissible allow C T) :
    avg P (fun G => directCost S (project σ G) stem d l) ≤
      avg P (fun G => directCost T (project σ G) stem d l) := by
  rw [expected_factorization P σ S hα hs.2.1 (by rw [hs.1]; exact cov),
    expected_factorization P σ T hα ht.2.1 (by rw [ht.1]; exact cov)]
  exact ((certified_optimum _ stem d l allow F base step S C hs).2.mpr tight).ge.trans
    (certified_optimum _ stem d l allow F base step T C ht).1

theorem risk_of_reports {α β ι : Type} (P : Law α) (reports : Finset ι)
    (likelihood : ι → Tree α → ℝ) (mass : ι → ℝ)
    (positive : ∀ i ∈ reports, 0 < mass i)
    (loss : β → Tree α → ℝ) (choose rival : ι → β)
    (better : ∀ i ∈ reports,
      let Q := P.map fun p => (p.1 * likelihood i p.2 / mass i, p.2)
      avg Q (loss (choose i)) ≤ avg Q (loss (rival i))) :
    (∑ i ∈ reports, avg P (fun G => likelihood i G * loss (choose i) G)) ≤
      ∑ i ∈ reports, avg P (fun G => likelihood i G * loss (rival i) G) := by
  apply Finset.sum_le_sum
  intro i hi
  have hm := positive i hi
  have identity (a : β) : avg P (fun G => likelihood i G * loss a G) =
      mass i * avg (P.map fun p => (p.1 * likelihood i p.2 / mass i, p.2)) (loss a) := by
    unfold avg
    rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]
    field_simp
  rw [identity, identity]
  exact mul_le_mul_of_nonneg_left (better i hi) hm.le

private lemma total_error {ι : Type} (xs : List ι) (u v : ι → ℝ) (ε : ℝ)
    (bound : ∀ x ∈ xs, |u x - v x| ≤ ε) :
    |(xs.map u).sum - (xs.map v).sum| ≤ (xs.length : ℝ) * ε := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_comm, add_mul, one_mul, add_comm _ ε]
    exact (abs_add_le _ _).trans (add_le_add (bound x List.mem_cons_self)
      (ih fun y hy => bound y (List.mem_cons_of_mem _ hy)))

theorem split_error {α : Type} [DecidableEq α] (P Q : Law α) (stem : Bool) (d l : ℝ)
    (S : Tree α) (ε : ℝ)
    (bound : ∀ p ∈ localSplits S,
      |splitWeight P stem d l p.1 p.2 - splitWeight Q stem d l p.1 p.2| ≤ ε) :
    |(expectedCost P stem d l S - d * internalWithin P (support S)) -
      (expectedCost Q stem d l S - d * internalWithin Q (support S))| ≤
      ((localSplits S).length : ℝ) * ε := by
  rw [expectedCost, expectedCost, add_sub_cancel_left, add_sub_cancel_left]
  exact total_error (localSplits S) (fun p => splitWeight P stem d l p.1 p.2)
    (fun p => splitWeight Q stem d l p.1 p.2) ε bound

theorem stability {ι : Type} (good : ι → Prop) (realCost estimated : ι → ℝ)
    (ε : ℝ) (bound : ∀ S, good S → |realCost S - estimated S| ≤ ε)
    (S : ι) (ok : good S)
    (best : ∀ T, good T → estimated S ≤ estimated T) (T : ι) (valid : good T) :
    realCost S ≤ realCost T + 2*ε ∧
      (estimated S + 2*ε < estimated T → realCost S < realCost T) := by
  have u := (abs_le.mp (bound S ok)).2
  have v := (abs_le.mp (bound T valid)).1
  constructor
  · linarith [best T valid]
  · intro h
    linarith

end ReconciliationUncertainty
