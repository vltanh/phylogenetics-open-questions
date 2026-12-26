module

public import RootDependence.TraceSearch

@[expose] public section

namespace RootDependence

def rootCandidates (x y z : List DNA) : List ℕ :=
  (search (singletonProfile y) (singletonProfile z)).traces.map fun cols =>
    traceCost cols + (search (traceMedian cols) (singletonProfile x)).cost

def computedRoot (x y z : List DNA) : ℕ := (rootCandidates x y z).min?.getD 0

theorem rootScore_computed (x y z : List DNA) : rootScore x y z = computedRoot x y z := by
  let cand := rootCandidates x y z
  let S : Set ℕ := {k | ∃ cols, optimalTrace (singletonProfile y) (singletonProfile z) cols ∧
    k = traceCost cols + profileCost (traceMedian cols) (singletonProfile x)}
  have hmem (k : ℕ) : k ∈ S ↔ k ∈ cand := by
    unfold cand rootCandidates
    rw [List.mem_map]
    constructor
    · rintro ⟨cols, ht, rfl⟩
      exact ⟨cols, (search_spec _ _ _).mpr ht, by rw [profileCost_search]⟩
    · rintro ⟨cols, ht, rfl⟩
      exact ⟨cols, (search_spec _ _ _).mp ht, by rw [profileCost_search]⟩
  obtain ⟨p, hp⟩ := optimalTrace_exists (singletonProfile y) (singletonProfile z)
  have hnonempty : S.Nonempty := ⟨_, ⟨p, hp, rfl⟩⟩
  obtain ⟨k, hk⟩ := hnonempty
  have hc : cand ≠ [] := List.ne_nil_of_mem ((hmem k).mp hk)
  have hmin := List.min?_eq_some_min hc
  obtain ⟨hm, hl⟩ := List.min?_eq_some_iff.mp hmin
  change sInf S = cand.min?.getD 0
  rw [hmin]
  exact le_antisymm (Nat.sInf_le ((hmem _).mpr hm))
    (le_csInf ⟨k, hk⟩ fun t ht => hl t ((hmem t).mp ht))

def uniqueLengths (x y z : List DNA) : Prop :=
  let left := (search (singletonProfile y) (singletonProfile z)).traces
  left.length = 1 ∧ (search (traceMedian (left.headD [])) (singletonProfile x)).traces.length = 1

theorem unique_of_lengths (x y z : List DNA) (h : uniqueLengths x y z) :
    uniqueLocalPaths x y z := by
  unfold uniqueLengths at h
  dsimp only at h
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h.1
  have hnext := h.2
  rw [hp] at hnext
  simp only [List.headD_cons] at hnext
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hnext
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · rw [← search_spec, hp]
    simp
  · intro t ht
    rw [← search_spec, hp] at ht
    simpa using ht
  · rw [← search_spec, hq]
    simp
  · intro t ht
    rw [← search_spec, hq] at ht
    simpa using ht

open DNA in
theorem three_word_root_scores :
    rootScore [A] [A,C,C] [G,G,A] = 5 ∧
    rootScore [A,C,C] [A] [G,G,A] = 4 ∧
    rootScore [G,G,A] [A] [A,C,C] = 4 := by
  simp only [rootScore_computed]
  decide +kernel

open DNA in
theorem unique_traces_counterexample :
    let x := [G,A,A,C,C]
    let y := [G,C,C,C,C,G,G,A]
    let z := [C,G,A,C,A,A,A]
    uniqueLocalPaths x y z ∧ uniqueLocalPaths y x z ∧ uniqueLocalPaths z x y ∧
      rootScore x y z = 9 ∧ rootScore y x z = 8 ∧ rootScore z x y = 8 := by
  dsimp only
  refine ⟨unique_of_lengths _ _ _ ?_, unique_of_lengths _ _ _ ?_, unique_of_lengths _ _ _ ?_, ?_, ?_, ?_⟩
  · unfold uniqueLengths
    decide +kernel
  · unfold uniqueLengths
    decide +kernel
  · unfold uniqueLengths
    decide +kernel
  · rw [rootScore_computed]
    decide +kernel
  · rw [rootScore_computed]
    decide +kernel
  · rw [rootScore_computed]
    decide +kernel

end RootDependence
