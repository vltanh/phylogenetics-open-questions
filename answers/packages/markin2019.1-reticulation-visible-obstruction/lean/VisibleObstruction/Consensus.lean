module
public import VisibleObstruction.Voting

@[expose] public noncomputable section
namespace VisibleObstruction

theorem best_decoder {m l : ℕ} (Q : Fin m → Clades l) (k : ℕ) :
    IsLeast {r : ℕ | ∃ (s : Fin m → Switch k) (F : Switch k → Clades l),
      r = ∑ i, rf (Q i) (F (s i))} (bestBound Q k) := by
  constructor
  · obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Fin m → Switch k))) Finset.univ_nonempty (relaxedError Q)
    exact ⟨s,majority Q s,hs.trans (majority_exact Q s).symm⟩
  · rintro _ ⟨s,F,rfl⟩
    have a : bestBound Q k ≤ relaxedError Q s :=
      Finset.inf'_le _ (Finset.mem_univ s)
    exact a.trans (le_trans (Nat.le_add_right ..) (omissions_paid Q s F))

theorem nearest_budget {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (s : Fin m → Switch k)
    (e : ∀ i, embeddingCost N (Q i) = rf (Q i) (display N (s i))) :
    bestBound Q k + misses Q s (display N) ≤ ∑ i, embeddingCost N (Q i) := by
  have a : bestBound Q k ≤ relaxedError Q s :=
    Finset.inf'_le _ (Finset.mem_univ s)
  simp_rw [e]
  exact le_trans (Nat.add_le_add_right a _) (omissions_paid Q s _)

theorem tight_consensus {n m l k : ℕ} (N : Network n k l) (Q : Fin m → Clades l)
    (e : (∑ i, embeddingCost N (Q i)) = bestBound Q k)
    (C : Finset (Fin l)) (a : ∀ i, C ∈ Q i) (i : Fin m) (t : Switch k)
    (p : embeddingCost N (Q i) = rf (Q i) (display N t)) :
    C ∈ display N t := by
  have each : ∀ j, ∃ u : Switch k, embeddingCost N (Q j) = rf (Q j) (display N u) := by
    intro j
    obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Switch k))) Finset.univ_nonempty
      (fun u => rf (Q j) (display N u))
    exact ⟨u,hu⟩
  choose r h using each
  let s := Function.update r i t
  have hs (j) : embeddingCost N (Q j) = rf (Q j) (display N (s j)) := by
    by_cases eq : j = i
    · subst j; simpa [s] using p
    · simpa [s,eq] using h j
  have b := nearest_budget N Q s hs
  rw [e] at b
  have h₀ : misses Q s (display N) = 0 := by omega
  rw [misses,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h₀
  specialize h₀ i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h₀
  specialize h₀ C (Finset.mem_univ C)
  simpa [a,s] using h₀

end VisibleObstruction
