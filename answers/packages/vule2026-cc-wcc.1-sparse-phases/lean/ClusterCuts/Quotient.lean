module

public import ClusterCuts.QuotientCriterion
public import ClusterCuts.QuotientRun

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

/-- **Proposition 1** (`prop:quotient`). Constant-threshold recovery is
equivalent to a qualifying cut in each nontrivial induced quotient. -/
theorem constant_quotient_iff {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (k : ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (inside : ∀ i : Fin K, Robust w k (block m i))
    (output : Finset (Finset (Vertex K m)))
    (run : RefinesByMinCut w (fun _ => k) univ output) :
    output = plantedPartition K m ↔ ∀ S : Finset (Fin K), 2 ≤ S.card →
      ∃ A, ProperSide S A ∧ cutWeight (interWeight w) S A ≤ k := by
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0,hK⟩, mem_univ _⟩
  have hi : ∀ i j, 0 ≤ interWeight w i j :=
    fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _ _))
  rw [← group_univ K m] at run
  obtain ⟨P, hP, rfl⟩ := project_quotient_run hm w (fun _ => k) hw
    (fun _ i _ => inside i) univ output run
  rw [planted_image, image_inj (group_injective hm),
    constant_singleton_output_iff _ hi k _ P hne hP]
  simp only [subset_univ, forall_true_left]

/-- The local thresholds may vary if every proper quotient cut has the
same eligibility as in the comparison graph with a strict threshold. -/
theorem quotient_recovery_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (threshold : ℕ → ℝ)
    (b : Fin K → Fin K → ℝ) (c : ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hb : ∀ i j, 0 ≤ b i j)
    (inside : ∀ i : Fin K, ∀ n : ℕ, 1 ≤ n → n ≤ K →
      Robust w (threshold (n*m)) (block m i))
    (agrees : ∀ S A : Finset (Fin K), ProperSide S A →
      (cutWeight (interWeight w) S A ≤ threshold (S.card*m) ↔ cutWeight b S A < c))
    (output : Finset (Finset (Vertex K m))) (run : RefinesByMinCut w threshold univ output) :
    output = plantedPartition K m ↔ quotientEligible b c := by
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hi (S : Finset (Fin K)) (i : Fin K) (h : i ∈ S) :
      Robust w (threshold (S.card*m)) (block m i) :=
    inside i S.card (card_pos.mpr ⟨i,h⟩) (by simpa using card_le_univ S)
  rw [← group_univ K m] at run
  obtain ⟨P, hP, rfl⟩ := project_quotient_run hm w threshold hw hi univ output run
  have hereditary (S A T : Finset (Fin K)) (ha : ProperSide S A)
      (cheap : cutWeight (interWeight w) S A ≤ threshold (S.card*m))
      (ht : T ⊆ S) (hp : ProperSide T (T ∩ A)) :
      cutWeight (interWeight w) T (T ∩ A) ≤ threshold (T.card*m) := by
    exact (agrees T _ hp).mpr
      ((cutWeight_restrict b hb ht A).trans_lt ((agrees S A ha).mp cheap))
  rw [planted_image, image_inj (group_injective hm),
    singleton_output_iff _ _ hereditary _ P hne hP]
  constructor
  · intro h S hs
    obtain ⟨A, ha, cheap⟩ := h S (subset_univ _) hs
    exact ⟨A, ha, (agrees S A ha).mp cheap⟩
  · intro h S _ hs
    obtain ⟨A, ha, cheap⟩ := h S hs
    exact ⟨A, ha, (agrees S A ha).mpr cheap⟩

theorem quotient_run_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (threshold : ℕ → ℝ)
    (b : Fin K → Fin K → ℝ) (c : ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hb : ∀ i j, 0 ≤ b i j)
    (inside : ∀ i : Fin K, ∀ n : ℕ, 1 ≤ n → n ≤ K →
      Robust w (threshold (n*m)) (block m i))
    (agrees : ∀ S A : Finset (Fin K), ProperSide S A →
      (cutWeight (interWeight w) S A ≤ threshold (S.card*m) ↔ cutWeight b S A < c)) :
    RefinesByMinCut w threshold univ (plantedPartition K m) ↔ quotientEligible b c := by
  constructor
  · intro run
    exact (quotient_recovery_iff hK hm w threshold b c hw hb inside agrees _ run).mp rfl
  · intro h
    obtain ⟨P, run⟩ := minCut_exists w threshold univ
    have he := (quotient_recovery_iff hK hm w threshold b c hw hb inside agrees P run).mpr h
    exact he ▸ run

end ClusterCuts
