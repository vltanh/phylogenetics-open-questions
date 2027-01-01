module

public import CriticalCensus.Reach

@[expose] public noncomputable section

namespace CriticalCensus

variable {q b n : ℕ} {M : Channel q}

private theorem replicate_reach (hM : Stochastic M) {i j : Fin q} {k : ℕ}
    (h : reachableList b M n [i] (List.replicate k j)) (m : ℕ) :
    reachableList b M n (List.replicate m i) (List.replicate (m * k) j) := by
  induction m with
  | zero => simp [reachableList]
  | succ m ih =>
    rw [List.replicate_succ, show i :: List.replicate m i = [i] ++ List.replicate m i from rfl,
      reach_append hM]
    refine ⟨_, _, h, ih, ?_⟩
    rw [Nat.succ_mul, Nat.add_comm, List.replicate_add]

/-- A generation of `b` children consists of `b` independent single-child transitions. -/
private theorem reach_children (hM : Stochastic M) (b : ℕ) {i j : Fin q} (h : 0 < M i j) :
    reachableList b M 1 [i] (List.replicate b j) := by
  have h1 : reachableList 1 M 1 [i] (List.replicate 1 j) := by
    simpa [reachableList, forest, offspring, draw] using h
  have ha : offspring 1 (List.replicate b i) = List.replicate b i := List.flatMap_singleton' _
  have hb : offspring b [i] = List.replicate b i := by simp [offspring]
  simpa only [reachableList, forest, ha, hb, Nat.mul_one] using replicate_reach hM h1 b

private theorem path_reach (hM : Stochastic M) (b : ℕ) {i j : Fin q}
    (hn : 0 < (M ^ n) i j) : reachableList b M n [i] (List.replicate (b^n) j) := by
  induction n generalizing i with
  | zero =>
    have hij : i = j := by
      by_contra h
      simp [h] at hn
    subst j
    simp [reachableList, forest]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (hM.1 i k) (Matrix.pow_apply_nonneg hM.1 n k j))] at hn
    obtain ⟨k, _, hk⟩ := hn
    obtain ⟨hik, hkj⟩ := (mul_pos_iff.mp hk).resolve_right
      (fun h => (hM.1 i k).not_gt h.1)
    rw [pow_succ', Nat.add_comm n 1, reach_cut hM b 1 n]
    exact ⟨_, reach_children hM b hik, replicate_reach hM (ih hkj) b⟩

theorem pure_reachable {d b L : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (hpow : ∀ i j, 0 < (M ^ L) i j) (n : ℕ) (hn : L ≤ n) (i j : Fin (d+1)) :
    reachableList b M n [i] (List.replicate (b^n) j) := by
  apply path_reach hM
  induction n, hn using Nat.le_induction generalizing i with
  | base => exact hpow i j
  | succ n _ ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hrow : 0 < ∑ k, M i k := by simp [hM.2]
    obtain ⟨k, hk, hik⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => hM.1 i k)).mp hrow
    exact Finset.sum_pos' (fun a _ => mul_nonneg (hM.1 i a) (ih a).le)
      ⟨k, hk, mul_pos hik (ih k)⟩

end CriticalCensus
