module

public import SparseClades.Defs

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge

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
    simp [hC, ha, hb]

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
    exact ⟨Finset.ne_empty_iff_nonempty.mpr hC, ⟨D, hD, h⟩⟩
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

omit [DecidableEq α] in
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

end SparseClades
