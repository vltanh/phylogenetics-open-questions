module

public import CriticalCensus.Subnetwork

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem counts_map {q r : ℕ} (e : Fin r ↪ Fin q) (x : Level r) :
    counts (x.map e) = Function.extend e (counts x) 0 := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hi
    rw [e.injective.extend_apply]
    exact List.count_map_of_injective x e e.injective k
  · rw [Function.extend_apply' _ _ _ hi]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨k, _, hk⟩ := List.mem_map.mp h
    exact hi ⟨k, hk⟩

private theorem restriction_law {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hR : Closed M (Set.range e)) (b n : ℕ) (i : Fin r) (f : Counts q → ℝ) :
    law b M n (e i) f =
      law b (restricted M e) n i (fun c => f (Function.extend e c 0)) := by
  unfold law
  rw [← List.map_singleton (f := e) (a := i), restriction_forest hR]
  simp only [counts_map]

theorem restriction_tv {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hM : Stochastic M) (hR : Closed M (Set.range e)) (b n : ℕ) (i j : Fin r) :
    distance b M n (e i) (e j) = distance b (restricted M e) n i j := by
  apply le_antisymm
  · refine distance_le fun f hf => ?_
    rw [restriction_law hR, restriction_law hR]
    exact le_distance (restriction_stochastic hM hR) b n i j fun c => hf (Function.extend e c 0)
  · refine distance_le fun f hf => ?_
    have h := le_distance hM b n (e i) (e j) (f := fun c => f (c ∘ e)) (fun c => hf _)
    rw [restriction_law hR, restriction_law hR] at h
    have hproj (c : Counts r) : Function.extend e c 0 ∘ e = c :=
      funext fun k => e.injective.extend_apply c 0 k
    simpa only [hproj] using h

end CriticalCensus
