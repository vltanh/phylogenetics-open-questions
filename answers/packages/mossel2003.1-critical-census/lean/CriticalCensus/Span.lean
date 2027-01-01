module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

def projected {d : ℕ} (xs : Level (d+1)) : Fin d → ℤ :=
  fun i => counts xs i.castSucc

def blockSet {d : ℕ} (b : ℕ) (M : Channel (d+1)) (L : ℕ) : Set (Fin d → ℤ) :=
  {s | ∃ i y, reachableList b M L [i] y ∧ s = projected y}

theorem span_inclusion {d b L n : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (hn : L ≤ n) {x y : Level (d+1)} (hy : reachableList b M n x y) :
    projected y ∈ AddSubgroup.closure (blockSet b M L) := by
  rw [← Nat.sub_add_cancel hn, reach_cut hM] at hy
  obtain ⟨z, -, hz⟩ := hy
  induction z generalizing y with
  | nil =>
    have hy : y = [] := by
      by_contra h
      simp [reachableList, h] at hz
    subst y
    have hzero : projected ([] : Level (d+1)) = 0 := by
      ext
      simp [projected, counts]
    rw [hzero]
    exact AddSubgroup.zero_mem _
  | cons i z ih =>
    obtain ⟨u, v, hu, hv, rfl⟩ := (reach_append hM b L [i] z y).mp hz
    have hadd : projected (u ++ v) = projected u + projected v := by
      ext
      simp [projected]
    rw [hadd]
    refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (ih hv)
    exact ⟨i, u, hu, rfl⟩

end CriticalCensus
