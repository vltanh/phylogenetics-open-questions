module

public import RootDependence.Defs

public section

namespace RootDependence

theorem endpoints_are_both_medians {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0) (y z : α) :
    y ∈ metricInterval distance y z ∧ z ∈ metricInterval distance y z := by
  simp [metricInterval, diagonal]

theorem split_edge_preserves_minimum {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z) (x z : α) :
    IsLeast {k | ∃ y, k = distance x y + distance y z} (distance x z) := by
  refine ⟨⟨x, by simp [diagonal]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact triangle x y z

theorem metric_exact_at_root_iff {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (symmetric : ∀ x y, distance x y = distance y x) (x y z : α) :
    metricRootScore distance x y z = metricTriple distance x y z ↔
      ∃ m ∈ metricInterval distance y z,
        distance x m + distance y m + distance z m = metricTriple distance x y z := by
  let S := {k | ∃ m ∈ metricInterval distance y z, k = distance x m}
  have hS : S.Nonempty :=
    ⟨distance x y, ⟨y, (endpoints_are_both_medians distance diagonal y z).1, rfl⟩⟩
  obtain ⟨m, hm, he⟩ := Nat.sInf_mem hS
  have score (n : α) (hn : n ∈ metricInterval distance y z) :
      distance x n + distance y n + distance z n = distance y z + distance x n := by
    change distance y n + distance n z = distance y z at hn
    rw [symmetric z n]
    omega
  constructor
  · intro h
    change distance y z + sInf S = metricTriple distance x y z at h
    exact ⟨m, hm, (score m hm).trans (by rwa [← he])⟩
  · rintro ⟨n, hn, hnmin⟩
    apply le_antisymm
    · have hmin : sInf S ≤ distance x n := Nat.sInf_le ⟨n, hn, rfl⟩
      unfold metricRootScore
      change distance y z + sInf S ≤ _
      rw [← hnmin, score n hn]
      omega
    · have hmin : metricTriple distance x y z ≤ distance x m + distance y m + distance z m :=
        Nat.sInf_le ⟨m, rfl⟩
      rw [score m hm, ← he] at hmin
      exact hmin

theorem metric_no_variation_invariance {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (symmetric : ∀ x y, distance x y = distance y x) (x y z : α)
    (hx : ∀ m ∈ metricInterval distance y z, distance x m = distance x y)
    (hy : ∀ m ∈ metricInterval distance x z, distance y m = distance y x)
    (hz : ∀ m ∈ metricInterval distance x y, distance z m = distance z x) :
    metricRootScore distance x y z = metricRootScore distance y x z ∧
      metricRootScore distance x y z = metricRootScore distance z x y := by
  have const (a b c : α) (h : ∀ m ∈ metricInterval distance b c, distance a m = distance a b) :
      metricRootScore distance a b c = distance b c + distance a b := by
    let S : Set ℕ := {k | ∃ m ∈ metricInterval distance b c, k = distance a m}
    have hmem : distance a b ∈ S := ⟨b, (endpoints_are_both_medians distance diagonal b c).1, rfl⟩
    have hmin : sInf S = distance a b := by
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨_, hmem⟩
      rintro k ⟨m, hm, rfl⟩
      exact (h m hm).ge
    change distance b c + sInf S = _
    rw [hmin]
  have hxy := hx z (endpoints_are_both_medians distance diagonal y z).2
  have hyz := hy z (endpoints_are_both_medians distance diagonal x z).2
  rw [const x y z hx, const y x z hy, const z x y hz]
  have hs := symmetric x y
  have ht := symmetric x z
  omega

end RootDependence
