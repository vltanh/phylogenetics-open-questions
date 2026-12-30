module

public import SparseClades.Sparse

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge

open Finset
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem compatible_symm (A B : Finset α) (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

omit [DecidableEq α] in
theorem conflict_filter_laminar (R : Finset (Finset α)) : Laminar (conflictFilter R) := by
  classical
  intro A hA B hB
  exact (Finset.mem_filter.mp hA).2 B (Finset.mem_filter.mp hB).1

omit [DecidableEq α] in
theorem conflict_filter_eq (R : Finset (Finset α)) (hR : Laminar R) :
    conflictFilter R = R := by
  classical
  ext A
  simp only [conflictFilter, Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, hR A h⟩⟩

theorem hybrid_laminar (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) : Laminar (hybrid U S q τ) :=
  conflict_filter_laminar _

/-- Compatible high-frequency anchors survive the conservative conflict rule. -/
theorem anchors_retained (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) (hA : Laminar (anchors K q τ)) :
    anchors K q τ ⊆ conflictFilter (preliminary U S K q τ) := by
  classical
  intro A hmem
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_union.mpr (Or.inl hmem), ?_⟩
  intro B hB
  rcases Finset.mem_union.mp hB with hb | hb
  · exact hA A hmem B hb
  · exact compatible_symm B A ((Finset.mem_filter.mp hb).2.2.2 A hmem)

theorem threshold_sound (p q τ : ℝ) (he : |q - p| ≤ τ)
    (hhigh : (1 : ℝ) / 3 + τ < q) : (1 : ℝ) / 3 < p := by
  have := (abs_le.mp he).2
  linarith

theorem positive_observed (p q τ : ℝ) (he : |q - p| ≤ τ)
    (hp : τ < p) : 0 < q := by
  have := (abs_le.mp he).1
  linarith

theorem zero_passes (x y τ : ℝ) (hy : y = 0) (he : |x - y| ≤ τ) :
    |x| ≤ τ := by simpa [hy] using he

theorem gap_rejects (x y τ : ℝ) (he : |x - y| ≤ τ)
    (hgap : 2 * τ < |y|) : τ < |x| := by
  have ht : |y| ≤ |y - x| + |x| := by
    have h := abs_add_le (y - x) x
    have heq : (y - x) + x = y := by ring
    rw [heq] at h
    exact h
  rw [abs_sub_comm] at ht
  linarith

/-- Literal clade probabilities and invariant margins imply exact finite-data recovery. -/
theorem preliminary_exact (U : Finset α) (S H : Finset (Finset α))
    (p q : Finset α → ℝ) (τ : ℝ)
    (hHS : H ⊆ S) (hH : Laminar H)
    (hfreq : ∀ A ∈ S, |q A - p A| ≤ τ)
    (hpositive : ∀ A ∈ H, τ < p A)
    (hsafe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ) / 3)
    (hzero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b →
      invariant S p A C a b = 0)
    (hgap : ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧
      2 * τ < |invariant S p A C a b|)
    (herror : ∀ A ∈ S, ∀ C a b, Admissible U A C a b →
      |invariant S q A C a b - invariant S p A C a b| ≤ τ) :
    preliminary U S (candidates S q) q τ = H := by
  classical
  let K := candidates S q
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hAnchor : anchors K q τ ⊆ H := by
    intro A hA
    have hA' := Finset.mem_filter.mp hA
    by_contra hn
    have hl := threshold_sound (p A) (q A) τ (hfreq A (hKS hA'.1)) hA'.2
    exact (not_lt_of_ge (hsafe A (hKS hA'.1) hn)) hl
  have hPass : ∀ A ∈ H, Pass U S q A τ := by
    intro A hA C a b had
    exact zero_passes _ _ τ (hzero A hA C a b had)
      (herror A (hHS hA) C a b had)
  have hReject : ∀ A ∈ S, A ∉ H → ¬Pass U S q A τ := by
    intro A hAS hn hp
    obtain ⟨C, a, b, had, hg⟩ := hgap A hAS hn
    have hl := gap_rejects _ _ τ (herror A hAS C a b had) hg
    exact (not_lt_of_ge (hp C a b had)) hl
  ext A
  constructor
  · intro hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hAnchor hA
    · have hA' := Finset.mem_filter.mp hA
      by_contra hn
      exact hReject A (hKS hA'.1) hn hA'.2.2.1
  · intro hA
    have hAK : A ∈ K := by
      apply Finset.mem_filter.mpr
      exact ⟨hHS hA, positive_observed (p A) (q A) τ
        (hfreq A (hHS hA)) (hpositive A hA)⟩
    by_cases hAnchorA : A ∈ anchors K q τ
    · exact Finset.mem_union.mpr (Or.inl hAnchorA)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      exact ⟨hAK, hAnchorA, hPass A hA, fun B hB => hH A hA B (hAnchor hB)⟩

theorem hybrid_exact (U : Finset α) (S H : Finset (Finset α))
    (p q : Finset α → ℝ) (τ : ℝ)
    (hHS : H ⊆ S) (hH : Laminar H)
    (hfreq : ∀ A ∈ S, |q A - p A| ≤ τ)
    (hpositive : ∀ A ∈ H, τ < p A)
    (hsafe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ) / 3)
    (hzero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b →
      invariant S p A C a b = 0)
    (hgap : ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧
      2 * τ < |invariant S p A C a b|)
    (herror : ∀ A ∈ S, ∀ C a b, Admissible U A C a b →
      |invariant S q A C a b - invariant S p A C a b| ≤ τ) :
    hybrid U S q τ = H := by
  unfold hybrid
  rw [preliminary_exact U S H p q τ hHS hH hfreq hpositive hsafe hzero hgap herror]
  exact conflict_filter_eq H hH

/-- Support reduction applies to the empirical table. -/
theorem pass_support_iff (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (A : Finset α) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0) :
    Pass U S q A τ ↔ Pass U K q A τ := by
  unfold Pass
  simp_rw [support_reduction S K q hKS hzero]

theorem hybrid_support_eq (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0)
    (hpos : ∀ D ∈ K, 0 < q D) :
    hybrid U S q τ = hybrid U K q τ := by
  classical
  have hcanS : candidates S q = K := by
    ext D
    simp only [candidates, Finset.mem_filter]
    constructor
    · rintro ⟨hD, hp⟩
      by_contra hn
      rw [hzero D hD hn] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    · intro hD; exact ⟨hKS hD, hpos D hD⟩
  have hcanK : candidates K q = K := by
    ext D
    simp only [candidates, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, hpos D h⟩⟩
  have hlow : lowAccepted U S K q τ = lowAccepted U K K q τ := by
    ext A
    simp only [lowAccepted, Finset.mem_filter]
    rw [pass_support_iff U S K q A τ hKS hzero]
  simp only [hybrid, hcanS, hcanK, preliminary, hlow]

end SparseClades
