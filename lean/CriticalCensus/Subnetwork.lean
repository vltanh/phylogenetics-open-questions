module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem restriction_stochastic {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hM : Stochastic M) (hR : Closed M (Set.range e)) : Stochastic (restricted M e) := by
  refine ⟨fun i j => hM.1 (e i) (e j), fun i => ?_⟩
  rw [← hM.2 (e i)]
  exact Fintype.sum_of_injective e e.injective _ _
    (hR (e i) (Set.mem_range_self i)) fun _ => rfl

private theorem restriction_draw {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hR : Closed M (Set.range e)) (x : Level r) (f : Level q → ℝ) :
    draw M (x.map e) f = draw (restricted M e) x (fun t => f (t.map e)) := by
  induction x generalizing f with
  | nil => rfl
  | cons i x ih =>
    rw [List.map_cons, draw, draw]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro j hj
      rw [hR (e i) (Set.mem_range_self i) j hj, zero_mul]
    · intro j
      rw [ih (fun t => f (e j :: t))]
      rfl

theorem restriction_forest {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hR : Closed M (Set.range e)) (b n : ℕ) (x : Level r) (f : Level q → ℝ) :
    forest b M n (x.map e) f = forest b (restricted M e) n x (fun t => f (t.map e)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : offspring b (x.map e) = (offspring b x).map e := by
      simp only [offspring, List.map_flatMap, List.flatMap_map, List.map_replicate]
    rw [forest, forest, he, restriction_draw hR]
    exact congrArg (draw (restricted M e) (offspring b x)) (funext ih)

end CriticalCensus
