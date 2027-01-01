module

public import CriticalCensus.Homogeneous
public import CriticalCensus.Span

@[expose] public noncomputable section

namespace CriticalCensus

private theorem pure_projected {d : ℕ} (n : ℕ) (a : Fin d) :
    projected (List.replicate n a.castSucc) =
      (fun k => if k = a then (n:ℤ) else 0) := by
  ext k
  by_cases h : k = a
  · subst k; simp [projected, counts]
  · have z : List.count k.castSucc (List.replicate n a.castSucc) = 0 :=
      List.count_eq_zero_of_not_mem (by simp [List.mem_replicate, h])
    simp [projected, counts, h,z]

private theorem pure_zero {d : ℕ} (n : ℕ) :
    projected (List.replicate n (Fin.last d)) = 0 := by
  ext k
  have z : List.count k.castSucc (List.replicate n (Fin.last d)) = 0 :=
    List.count_eq_zero_of_not_mem (by simp [List.mem_replicate])
  simp [projected, counts, z]

private theorem fill_zero {d b L : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (hpow : ∀ i j, 0 < (M ^ L) i j) (a : Fin (d+1)) (k : ℕ) :
    ∃ z, reachableList b M L (List.replicate k a) z ∧ projected z = 0 := by
  induction k with
  | zero =>
    refine ⟨[], by simp [reachableList], ?_⟩
    ext; simp [projected,counts]
  | succ k ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    let y := List.replicate (b^L) (Fin.last d)
    refine ⟨y++z, ?_, ?_⟩
    · rw [List.replicate_succ,
        show a :: List.replicate k a = [a] ++ List.replicate k a from rfl, reach_append hM]
      exact ⟨y,z,pure_reachable hM hpow L le_rfl a _,hz,rfl⟩
    · have hy : projected y = 0 := pure_zero _
      have add : projected (y++z) = projected y + projected z := by
        ext; simp [projected,counts]
      rw [add,hy,hz',zero_add]

/-- **Lemma 8** (`lem:lattice`). Shared generators and grid for all long blocks. -/
theorem common_lattice {d b L : ℕ} {M : Channel (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hpow : ∀ i j, 0 < (M ^ L) i j) :
    (0 : Fin d → ℤ) ∈ blockSet b M L ∧
    (∀ a : Fin d, (fun k => if k = a then (b:ℤ)^L else 0) ∈ blockSet b M L) ∧
    ∀ n ≥ 2*L, ∀ i : Fin (d+1),
      blockSet b M L ⊆ {s | ∃ y, reachableList b M n [i] y ∧ s = projected y} ∧
      {s | ∃ y, reachableList b M n [i] y ∧ s = projected y} ⊆
        (AddSubgroup.closure (blockSet b M L) : Set (Fin d → ℤ)) := by
  refine ⟨⟨Fin.last d, _, pure_reachable hM hpow L le_rfl _ (Fin.last d),
    (pure_zero _).symm⟩, ?_, ?_⟩
  · intro a
    refine ⟨Fin.last d, _, pure_reachable hM hpow L le_rfl _ a.castSucc, ?_⟩
    rw [pure_projected]; simp
  intro n hn i
  constructor
  · rintro s ⟨a,y,hy,rfl⟩
    let k := n-L
    have h₀ : L ≤ k := by unfold k; omega
    have hk : 0 < b ^ k := pow_pos (by omega) _
    obtain ⟨z,hz,hz'⟩ := fill_zero (b := b) hM hpow a (b^k - 1)
    refine ⟨y++z, ?_, ?_⟩
    · rw [show n = k + L by unfold k; omega, reach_cut hM]
      refine ⟨_, pure_reachable hM hpow k h₀ i a, ?_⟩
      have e : List.replicate (b^k) a = [a] ++ List.replicate (b^k-1) a := by
        conv => lhs; arg 1; rw [show b^k = (b^k-1)+1 by omega]
        rw [List.replicate_succ]; rfl
      rw [e, reach_append hM]
      exact ⟨y,z,hy,hz,rfl⟩
    · have add : projected (y++z) = projected y + projected z := by
        ext; simp [projected,counts]
      rw [add,hz',add_zero]
  · rintro s ⟨y,hy,rfl⟩
    exact span_inclusion hM (by omega) hy

end CriticalCensus
