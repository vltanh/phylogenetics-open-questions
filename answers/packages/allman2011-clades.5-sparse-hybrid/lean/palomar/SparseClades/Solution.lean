import Mathlib

-- Replayed from SparseClades/Defs.lean.
/-! Literal finite clade systems and the sparse hybrid estimator.
Biological MSC identities are not definitions: they occur as explicit hypotheses
of the deterministic transfer theorem, and are credited to Allman et al. (2011).
-/
namespace SparseCladesChallenge

open Finset

variable {α : Type*} [DecidableEq α]

def Compatible (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Laminar (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

/-- A rooted hierarchy recorded by its nontrivial clades. Multifurcations are allowed. -/
structure CladeTree (U : Finset α) where
  clades : Finset (Finset α)
  nontrivial : ∀ A ∈ clades, A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card
  compatible : Laminar clades

def universeClades (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter (fun A => 2 ≤ A.card ∧ A.card < U.card)

def Admissible (U A C : Finset α) (a b : α) : Prop :=
  A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card ∧
  C ⊆ U \ A ∧ C.Nonempty ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b

def coefficient (A C : Finset α) (a b : α) (D : Finset α) : ℝ :=
  if D \ A = C then
    (if a ∈ D then 1 else 0) - (if b ∈ D then 1 else 0)
  else 0

def invariant (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ S, p D * coefficient A C a b D

def bucket (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a : α) : ℝ :=
  ∑ D ∈ S, if D \ A = C ∧ a ∈ D then p D else 0

def outsideBuckets (S : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  (S.image (fun D => D \ A)).erase ∅

def Pass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C a b, Admissible U A C a b → |invariant S p A C a b| ≤ τ

def SparsePass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C ∈ outsideBuckets S A, ∀ a b,
    Admissible U A C a b → |bucket S p A C a - bucket S p A C b| ≤ τ

def empirical {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (trees : ι → Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ i, w i * (if D ∈ trees i then 1 else 0)

def treeScore (H : Finset (Finset α)) (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ H, coefficient A C a b D

noncomputable def candidates (S : Finset (Finset α)) (q : Finset α → ℝ) :=
  S.filter (fun A => 0 < q A)

noncomputable def anchors (K : Finset (Finset α)) (q : Finset α → ℝ) (τ : ℝ) :=
  K.filter (fun A => (1 : ℝ) / 3 + τ < q A)

noncomputable def lowAccepted (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) := by
  classical
  exact K.filter (fun A => A ∉ anchors K q τ ∧ Pass U S q A τ ∧
    ∀ B ∈ anchors K q τ, Compatible A B)

noncomputable def preliminary (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  anchors K q τ ∪ lowAccepted U S K q τ

noncomputable def conflictFilter (R : Finset (Finset α)) := by
  classical
  exact R.filter (fun A => ∀ B ∈ R, Compatible A B)

noncomputable def hybrid (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  conflictFilter (preliminary U S (candidates S q) q τ)

def l1Error (S : Finset (Finset α)) (p q : Finset α → ℝ) : ℝ :=
  ∑ D ∈ S, |p D - q D|

/-- Number of bucket-coordinate additions, excluding set and dictionary operations. -/
def coordinateUpdates (K : Finset (Finset α)) : ℕ :=
  ∑ A ∈ K, ∑ D ∈ K, (D ∩ A).card

def weightedMean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

noncomputable def badMass {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact ∑ ω, if ∃ j, τ < |err ω j| then w ω else 0

end SparseCladesChallenge

-- Replayed from SparseClades/Sparse.lean.
namespace SparseCladesChallenge

open Finset
variable {α : Type*} [DecidableEq α]

/-- The source's subset indexing and the positive fibre indexing describe the same terms. -/
theorem source_term_iff (A C D : Finset α) (a b : α)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hCA : Disjoint C A) :
    (D \ A = C ∧ a ∈ D ∧ b ∉ D) ↔
      ∃ E ⊆ A \ {a, b}, D = E ∪ {a} ∪ C := by
  classical
  constructor
  · rintro ⟨hD, haD, hbD⟩
    refine ⟨(D ∩ A) \ {a, b}, ?_, ?_⟩
    · intro x hx
      simp only [mem_sdiff, mem_inter, mem_insert, mem_singleton] at hx ⊢
      exact ⟨hx.1.2, hx.2⟩
    · ext x
      have hmem : (x ∈ D ∧ x ∉ A) ↔ x ∈ C := by
        rw [← hD]
        simp
      simp only [mem_union, mem_sdiff, mem_inter, mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl (Or.inr hxa)
        by_cases hxA : x ∈ A
        · exact Or.inl (Or.inl ⟨⟨hx, hxA⟩, by
            intro h; rcases h with h | h
            · exact hxa h
            · subst x; exact hbD hx⟩)
        · exact Or.inr (hmem.mp ⟨hx, hxA⟩)
      · rintro ((hx | hx) | hx)
        · exact hx.1.1
        · subst x; exact haD
        · exact (hmem.mpr hx).1
  · rintro ⟨E, hE, rfl⟩
    have hc : ∀ x ∈ C, x ∉ A := by
      intro x hx hxA
      exact (Finset.disjoint_left.mp hCA) hx hxA
    have heA : E ⊆ A := fun x hx => (Finset.mem_sdiff.mp (hE hx)).1
    have heb : b ∉ E := by
      intro h
      have := (Finset.mem_sdiff.mp (hE h)).2
      simp at this
    have hba : b ≠ a := Ne.symm hab
    refine ⟨?_, by simp, ?_⟩
    · ext x
      simp only [mem_sdiff, mem_union, mem_singleton]
      constructor
      · rintro ⟨(hx | hx) | hx, hn⟩
        · exact False.elim (hn (heA hx))
        · subst x; exact False.elim (hn ha)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hc x hx⟩
    · simp only [mem_union, mem_singleton, not_or]
      exact ⟨⟨heb, hba⟩, fun h => hc b h hb⟩

theorem coefficient_abs_le_one (A C D : Finset α) (a b : α) :
    |coefficient A C a b D| ≤ 1 := by
  unfold coefficient
  split_ifs <;> norm_num

theorem grouped_identity (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = bucket S p A C a - bucket S p A C b := by
  classical
  unfold invariant bucket
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  unfold coefficient
  by_cases hC : D \ A = C <;> by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;>
    simp [hC, ha, hb] <;> ring

theorem support_reduction (S K : Finset (Finset α)) (p : Finset α → ℝ)
    (hKS : K ⊆ S) (hp : ∀ D ∈ S, D ∉ K → p D = 0)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = invariant K p A C a b := by
  unfold invariant
  symm
  apply Finset.sum_subset hKS
  intro D hDS hDK
  simp [hp D hDS hDK]

theorem missing_bucket_zero (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) (hC : C.Nonempty)
    (hmiss : C ∉ outsideBuckets S A) : invariant S p A C a b = 0 := by
  classical
  unfold invariant
  apply Finset.sum_eq_zero
  intro D hD
  have hne : D \ A ≠ C := by
    intro h
    apply hmiss
    simp only [outsideBuckets, mem_erase, mem_image]
    exact ⟨Finset.nonempty_iff_ne_empty.mp hC, ⟨D, hD, h⟩⟩
  simp [coefficient, hne]

theorem pass_iff_sparse (U : Finset α) (S : Finset (Finset α))
    (p : Finset α → ℝ) (A : Finset α) (τ : ℝ) (hτ : 0 ≤ τ) :
    Pass U S p A τ ↔ SparsePass U S p A τ := by
  constructor
  · intro h C hC a b had
    rw [← grouped_identity]
    exact h C a b had
  · intro h C a b had
    by_cases hC : C ∈ outsideBuckets S A
    · rw [grouped_identity]
      exact h C hC a b had
    · rw [missing_bucket_zero S p A C a b had.2.2.2.2.1 hC]
      simpa using hτ

theorem invariant_sub (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b - invariant S q A C a b =
      invariant S (fun D => p D - q D) A C a b := by
  simp only [invariant, sub_mul, Finset.sum_sub_distrib]

theorem invariant_error_bound (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    |invariant S p A C a b - invariant S q A C a b| ≤ l1Error S p q := by
  rw [invariant_sub]
  unfold invariant l1Error
  calc
    |∑ D ∈ S, (p D - q D) * coefficient A C a b D| ≤
        ∑ D ∈ S, |(p D - q D) * coefficient A C a b D| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ S, |p D - q D| := by
      apply Finset.sum_le_sum
      intro D hD
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left
        (coefficient_abs_le_one A C D a b) (abs_nonneg (p D - q D))

theorem bucket_count_bound (S : Finset (Finset α)) (A : Finset α) :
    (outsideBuckets S A).card ≤ S.card := by
  exact le_trans (Finset.card_erase_le) (Finset.card_image_le)

theorem coordinate_update_bound (U : Finset α) (K : Finset (Finset α))
    (hK : ∀ D ∈ K, D ⊆ U) :
    coordinateUpdates K ≤ K.card * K.card * U.card := by
  unfold coordinateUpdates
  calc
    (∑ A ∈ K, ∑ D ∈ K, (D ∩ A).card) ≤
        ∑ _A ∈ K, ∑ _D ∈ K, U.card := by
      apply Finset.sum_le_sum
      intro A hA
      apply Finset.sum_le_sum
      intro D hD
      exact Finset.card_le_card (fun x hx => hK D hD (Finset.mem_inter.mp hx).1)
    _ = K.card * K.card * U.card := by simp [Nat.mul_assoc]

/-- Literal averaging of clade indicators commutes with invariant evaluation. -/
theorem empirical_score {ι : Type*} [Fintype ι] (S : Finset (Finset α))
    (w : ι → ℝ) (trees : ι → Finset (Finset α))
    (hS : ∀ i, trees i ⊆ S) (A C : Finset α) (a b : α) :
    invariant S (empirical w trees) A C a b =
      ∑ i, w i * treeScore (trees i) A C a b := by
  classical
  unfold invariant empirical treeScore
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  have hterm : ∀ D, (w i * (if D ∈ trees i then (1 : ℝ) else 0)) *
      coefficient A C a b D =
      if D ∈ trees i then w i * coefficient A C a b D else 0 := by
    intro D; split_ifs <;> simp_all
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hf : S.filter (fun D => D ∈ trees i) = trees i := by
    ext D
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS i h, h⟩⟩
  rw [hf]

theorem tree_score_bound (H : Finset (Finset α)) (A C : Finset α) (a b : α) :
    |treeScore H A C a b| ≤ (H.card : ℝ) := by
  unfold treeScore
  calc
    |∑ D ∈ H, coefficient A C a b D| ≤ ∑ D ∈ H, |coefficient A C a b D| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ H, (1 : ℝ) := by
      exact Finset.sum_le_sum (fun D hD => coefficient_abs_le_one A C D a b)
    _ = (H.card : ℝ) := by simp

/-- Taking a coordinate range checks every ordered pair, including implicit zeros. -/
theorem range_bound_iff (A : Finset α) (z : α → ℝ) (lo hi : α) (τ : ℝ)
    (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hmin : ∀ a ∈ A, z lo ≤ z a) (hmax : ∀ a ∈ A, z a ≤ z hi) :
    (∀ a ∈ A, ∀ b ∈ A, |z a - z b| ≤ τ) ↔ z hi - z lo ≤ τ := by
  constructor
  · intro h
    exact le_trans (le_abs_self _) (h hi hhi lo hlo)
  · intro h a ha b hb
    apply abs_le.mpr
    constructor <;> linarith [hmin a ha, hmax a ha, hmin b hb, hmax b hb]

theorem sharp_single_clade (t : ℝ) :
    invariant ({({0, 2} : Finset ℕ)} : Finset (Finset ℕ)) (fun _ => t)
      {0, 1} {2} 0 1 = t := by
  norm_num [invariant, coefficient]

/-- Observed support is contained in a union with at most m B members. -/
theorem profile_support_bound {ι : Type*} [Fintype ι]
    (trees : ι → Finset (Finset α)) (B : ℕ)
    (hB : ∀ i, (trees i).card ≤ B) :
    (Finset.univ.biUnion trees).card ≤ Fintype.card ι * B := by
  classical
  calc
    (Finset.univ.biUnion trees).card ≤ ∑ i, (trees i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i hi => hB i)
    _ = Fintype.card ι * B := by simp

end SparseCladesChallenge

-- Replayed from SparseClades/Recovery.lean.
namespace SparseCladesChallenge

open Finset
variable {α : Type*} [DecidableEq α]

theorem compatible_symm (A B : Finset α) (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem conflict_filter_laminar (R : Finset (Finset α)) : Laminar (conflictFilter R) := by
  classical
  intro A hA B hB
  exact (Finset.mem_filter.mp hA).2 B (Finset.mem_filter.mp hB).1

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

/-- Sparse execution is the same estimator; population identities still use S. -/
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

end SparseCladesChallenge

-- Replayed from SparseClades/Moments.lean.
namespace SparseCladesChallenge

open Finset

-- Match the Challenge's ambient universe reservation; no theorem gains this variable.
variable {α : Type*} [DecidableEq α]

/-- Finite weighted union bound for simultaneous errors, without distributional shortcuts. -/
theorem simultaneous_second_moment_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ) :
    τ ^ 2 * badMass w err τ ≤
      ∑ j, weightedMean w (fun ω => (err ω j) ^ 2) := by
  classical
  unfold badMass weightedMean
  rw [Finset.mul_sum]
  calc
    (∑ ω, τ ^ 2 * (if ∃ j, τ < |err ω j| then w ω else 0)) ≤
        ∑ ω, ∑ j, w ω * (err ω j) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω hω
      by_cases hb : ∃ j, τ < |err ω j|
      · simp only [hb, if_true]
        obtain ⟨j, hj⟩ := hb
        have hs : τ ^ 2 ≤ (err ω j) ^ 2 := by
          have h := pow_le_pow_left₀ hτ (le_of_lt hj) 2
          simpa only [sq_abs] using h
        calc
          τ ^ 2 * w ω ≤ w ω * (err ω j) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hs (hw ω)]
          _ ≤ ∑ j, w ω * (err ω j) ^ 2 := by
            exact Finset.single_le_sum (fun j _ => mul_nonneg (hw ω) (sq_nonneg _))
              (Finset.mem_univ j)
      · simp only [hb, if_false, mul_zero]
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw ω) (sq_nonneg _))
    _ = ∑ j, ∑ ω, w ω * (err ω j) ^ 2 := Finset.sum_comm

/-- Squaring an actual finite sum yields the complete diagonal/cross-moment sum. -/
theorem sum_second_moment_identity {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) =
      ∑ i, ∑ j, weightedMean w (fun ω => x i ω * x j ω) := by
  classical
  unfold weightedMean
  calc
    (∑ ω, w ω * (∑ i, x i ω) ^ 2) =
        ∑ ω, ∑ i, ∑ j, w ω * (x i ω * x j ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ ω, w ω * (x i ω * x j ω) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

theorem uncorrelated_sum_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) ≤
      (Fintype.card ι : ℝ) * B ^ 2 := by
  classical
  rw [sum_second_moment_identity]
  calc
    (∑ i, ∑ j, weightedMean w (fun ω => x i ω * x j ω)) =
        ∑ i, weightedMean w (fun ω => (x i ω) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · intro j hj hji
        exact hcross i j (Ne.symm hji)
      · intro hn; exact False.elim (hn (Finset.mem_univ i))
    _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum (fun i hi => hdiag i)
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp

theorem uncorrelated_average_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hm : 0 < (Fintype.card ι : ℝ))
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => ((∑ i, x i ω) / (Fintype.card ι : ℝ)) ^ 2) ≤
      B ^ 2 / (Fintype.card ι : ℝ) := by
  classical
  have hid : weightedMean w
      (fun ω => ((∑ i, x i ω) / (Fintype.card ι : ℝ)) ^ 2) =
      weightedMean w (fun ω => (∑ i, x i ω) ^ 2) / (Fintype.card ι : ℝ) ^ 2 := by
    unfold weightedMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω hω
    ring
  rw [hid]
  calc
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) / (Fintype.card ι : ℝ) ^ 2 ≤
        ((Fintype.card ι : ℝ) * B ^ 2) / (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (uncorrelated_sum_bound w x B hcross hdiag) (sq_nonneg _)
    _ = B ^ 2 / (Fintype.card ι : ℝ) := by
      field_simp [ne_of_gt hm]
      <;> ring

/-- Exact moment budgets allow arbitrary dependence between different tests. -/
theorem simultaneous_budget_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (v : J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ)
    (hv : ∀ j, weightedMean w (fun ω => (err ω j) ^ 2) ≤ v j) :
    τ ^ 2 * badMass w err τ ≤ ∑ j, v j := by
  calc
    τ ^ 2 * badMass w err τ ≤ ∑ j, weightedMean w (fun ω => (err ω j) ^ 2) :=
      simultaneous_second_moment_bound w err τ hw hτ
    _ ≤ ∑ j, v j := Finset.sum_le_sum (fun j hj => hv j)

end SparseCladesChallenge
