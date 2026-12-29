module

public import MedianBarrier.Words
public import MedianBarrier.Sharpness

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

theorem word_median_exists {α : Type*} {n : ℕ} (d : Option α → Option α → ℕ)
    (l : Fin n → List α) (S : Finset (Fin n)) :
    ∃ z, MetricMedian (wordMetric d) l S z := by
  let f (w : List α) := ∑ i ∈ S, wordMetric d w (l i)
  have h : (Set.range f).Nonempty := ⟨f [],[],rfl⟩
  obtain ⟨z,hz⟩ := Nat.sInf_mem h
  exact ⟨z,fun x => hz.le.trans (Nat.sInf_le (s := Set.range f) ⟨x,rfl⟩)⟩

theorem strict_word_bound {α : Type*} {n p : ℕ} (d : Option α → Option α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → List α) (x : List α)
    (hp : 2 ≤ p) (hn : p < n) (hx : 0 < metricStarCost (wordMetric d) l x) :
    ∃ z, AllMedians (wordMetric d) l p z ∧
      n*metricStarCost (wordMetric d) l z <
        finiteBound n p * metricStarCost (wordMetric d) l x := by
  exact all_ties_strict _ (words_metric d hd) l x hp hn hx (fun S _ => word_median_exists d l S)

theorem sharp_score {n p : ℕ} (a : ℕ) (r : List (Column (Letter n p))) :
    wordScore (sharpSymbol a) r = alignmentCost (sharp a) (3*a) r := by
  have he : (fun c : Column (Letter n p) => sharpSymbol a c.1 c.2) =
      columnCost (sharp a) (3*a) := by
    funext c
    rcases c with ⟨x,y⟩
    cases x <;> cases y <;> rfl
  rw [wordScore,he,alignmentCost]

theorem sharp_word {n p : ℕ} (a : ℕ) (w : List (Letter n p)) (x : Letter n p) :
    wordMetric (sharpSymbol a) w [x] = editTo (sharp a) (3*a) w x := by
  obtain ⟨h,⟨r,hl,hr,hc⟩⟩ := edit_to_is_column_minimum (sharp a) (3*a) w x
  apply le_antisymm
  · have hb := word_lower (sharpSymbol a) r
    rwa [hl,hr,sharp_score,hc] at hb
  · obtain ⟨s,hs,ht,hu⟩ := word_attained (sharpSymbol a) w [x]
    rw [sharp_score] at hu
    exact (h _ hs ht).trans hu.le

theorem sharp_objective {n p : ℕ} (a : ℕ) (w : List (Letter n p)) :
    metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w = sharpStar a w := by
  simp only [metricStarCost,sharpLeaves,sharp_word,sharpStar]

theorem sharp_seed {n p : ℕ} (a : ℕ) (w : List (Letter n p)) :
    AllMedians (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w ↔ SharpPool a w := by
  simp only [AllMedians,MetricMedian,sharpLeaves,sharp_word,SharpPool,SubsetMedian]

theorem hull_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) :
    MedianHull (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w ↔ Generated a w := by
  constructor
  · intro h
    induction h with
    | seed h => exact .seed ((sharp_seed a _).mp h)
    | step hk hle s _ x h ih =>
      have hex (i) : ∃ v, s i = [v] := by
        obtain ⟨v,_,hv⟩ := (iterated_pool_exact ha hp hn _).mp (ih i)
        exact ⟨v,hv⟩
      choose t ht using hex
      refine .step hk hle t (fun i => (ht i) ▸ ih i) x ?_
      simpa only [metricStarCost,ht,sharp_word,sampleCost] using h
  · intro h
    apply MedianHull.seed
    apply (sharp_seed a _).mpr
    exact (sharp_pool_exact ha hp hn w).mpr ((iterated_pool_exact ha hp hn w).mp h)

theorem sharp_word_witness (n p q : ℕ) (hp : 2 ≤ p) (hn : p < n) (hq : 1 ≤ q) :
    ∃ a, n < a ∧ IsMetricScoring (@sharpSymbol n p a) ∧
      (∀ w, metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w ≥ n*(a+1)) ∧
      (∀ w, MedianHull (wordMetric (sharpSymbol a)) (sharpLeaves n p) p w →
        (q*finiteBound n p-1) * (n*(a+1)) <
          q*n*metricStarCost (wordMetric (sharpSymbol a)) (sharpLeaves n p) w) := by
  obtain ⟨a,ha,hd,_,hw⟩ := finite_witness n p q hp hn hq
  have ha' : 1 ≤ a := by omega
  refine ⟨a,ha,hd,fun w => ?_,fun w hh => ?_⟩
  · rw [sharp_objective]
    exact (sharp_optimum hp hn ha w).1
  · rw [sharp_objective]
    simpa only [sharp_hub ha'] using hw w ((hull_exact ha' hp hn.le w).mp hh)

end

end MedianBarrier
