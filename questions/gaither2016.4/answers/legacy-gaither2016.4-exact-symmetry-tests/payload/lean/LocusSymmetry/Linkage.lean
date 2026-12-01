import LocusSymmetry.ExactTest
import LocusSymmetry.Convolution

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace LocusSymmetry

theorem rawScore_flip_all {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : rawScore (flipData (fun _ => true) x) = rawScore x := by
  rw [rawScore_action]
  simp [signedScore, signValue, rawScore, dataContrast, Finset.sum_neg_distrib]

/-- Whole-sign reversal supplies a second attaining orientation. -/
theorem tailCount_at_least_two {k : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    2 ≤ tailCount (fun s : Signs L => rawScore (flipData s x)) (rawScore x) := by
  classical
  have hne : (fun _ : L => false) ≠ (fun _ : L => true) := by
    intro h
    have h' := congrFun h (Classical.choice inferInstance)
    cases h'
  have hsub : ({(fun _ : L => false), (fun _ : L => true)} : Finset (Signs L)) ⊆
      Finset.univ.filter (fun s : Signs L => rawScore x ≤ rawScore (flipData s x)) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · subst s
      simp
    · have h' := Finset.mem_singleton.mp h
      subst s
      simp [rawScore_flip_all]
  have hc := Finset.card_le_card hsub
  simpa [tailCount, hne] using hc

theorem orbitP_floor {k : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    {lengths : L → ℕ} (x : Data k L lengths) :
    (2 : ℝ) / (2 ^ Fintype.card L : ℝ) ≤ orbitP x := by
  have hc : (2 : ℝ) ≤
      (tailCount (fun s : Signs L => rawScore (flipData s x)) (rawScore x) : ℝ) := by
    exact_mod_cast tailCount_at_least_two x
  unfold orbitP
  rw [signs_card]
  push_cast
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- A single locus always has p=1, irrespective of its sequence length. -/
theorem single_locus_pvalue {k m : ℕ} (x : Data k (Fin 1) (fun _ => m)) :
    orbitP x = 1 := by
  classical
  have hs (s : Signs (Fin 1)) : rawScore (flipData s x) = rawScore x := by
    rw [rawScore_action]
    cases h : s 0 <;>
      simp [signedScore, rawScore, dataContrast, signValue, h]
  simp [orbitP, tailCount, hs, signs_card]

theorem subsetScore_endpoints (r : ℕ) :
    subsetScore r ∅ = r ∧ subsetScore r Finset.univ = r := by
  constructor <;> simp [subsetScore, two_mul]

theorem subsetScore_top_iff (r : ℕ) (a : Finset (Fin r)) :
    r ≤ subsetScore r a ↔ a = ∅ ∨ a = Finset.univ := by
  have hcard : a.card ≤ r := by simpa using Finset.card_le_univ a
  have hcard' : (a.card : ℤ) ≤ r := by exact_mod_cast hcard
  have hc : (r : ℤ) ≤ |2 * (a.card : ℤ) - r| ↔ a.card = 0 ∨ a.card = r := by
    rw [le_abs]
    omega
  have hr : (r ≤ subsetScore r a) ↔ (r : ℤ) ≤ |2 * (a.card : ℤ) - r| := by
    simp only [subsetScore, ← Int.natCast_natAbs, Nat.cast_le]
  rw [hr, hc]
  constructor
  · rintro (h | h)
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr ((Finset.card_eq_iff_eq_univ a).mp (by simpa using h))
  · rintro (rfl | rfl) <;> simp

theorem subset_top_tail_count (r : ℕ) (hr : 0 < r) :
    tailCount (subsetScore r) r = 2 := by
  classical
  have he : (Finset.univ.filter fun a : Finset (Fin r) => r ≤ subsetScore r a) =
      {∅, Finset.univ} := by
    ext a
    simp [subsetScore_top_iff]
  have hne : (∅ : Finset (Fin r)) ≠ Finset.univ := by
    intro h
    have hh := congrArg Finset.card h
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hh
    omega
  simpa [tailCount, he, hne]

/-- The exact p-value produced by incorrectly splitting one repeated locus into sites. -/
theorem independent_repetitions_pvalue (r : ℕ) (hr : 0 < r) :
    rankP (subsetScore r) Finset.univ = (2 : ℝ) / (2 ^ r : ℝ) := by
  unfold rankP
  rw [(subsetScore_endpoints r).2, subset_top_tail_count r hr]
  simp

theorem repeated_endpoint_pvalues_equal (r : ℕ) :
    rankP (subsetScore r) ∅ = rankP (subsetScore r) Finset.univ := by
  unfold rankP
  rw [(subsetScore_endpoints r).1, (subsetScore_endpoints r).2]

/-- The symmetric two-orientation locus law has rejection probability one under site swaps. -/
theorem linked_repetition_rejects (r : ℕ) (hr : 0 < r) (alpha : ℝ)
    (ha : (2 : ℝ) / (2 ^ r : ℝ) ≤ alpha) :
    rejectionMass (fun _ : Bool => (1 / 2 : ℝ))
      (fun b => rankP (subsetScore r) (if b then Finset.univ else ∅)) alpha = 1 := by
  unfold rejectionMass
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false,
    repeated_endpoint_pvalues_equal, independent_repetitions_pvalue r hr,
    if_pos ha]
  norm_num

end LocusSymmetry
