import EssentialMedian.Ultrametric
import EssentialMedian.Essential
import Mathlib.Tactic.FinCases

/-! An exact four-taxon counterexample, with an ambient uniqueness certificate. -/
namespace EssentialMedian

def fourCenter (p : TaxonPair (Fin 4)) : ℝ :=
  2 * (max p.val.1.val p.val.2.val : ℕ)

def fourLabel (p : TaxonPair (Fin 4)) : Fin 3 :=
  ⟨max p.val.1.val p.val.2.val - 1, by
    have ha := p.val.1.isLt
    have hb := p.val.2.isLt
    omega⟩

def fourHeight (i : Fin 3) : ℝ := 2 * ((i.val : ℝ) + 1)

instance : Nonempty (TaxonPair (Fin 4)) := ⟨⟨(0,1), by decide⟩⟩

lemma four_max_pos (p : TaxonPair (Fin 4)) :
    0 < max p.val.1.val p.val.2.val := by
  by_contra! h
  apply p.property
  apply Fin.ext
  omega

theorem four_ultrametric : IsUltrametric fourCenter := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h : (0 : ℝ) < (max a.val b.val : ℕ) := by
      exact_mod_cast four_max_pos ⟨(a,b),hab⟩
    unfold fourCenter
    positivity
  · intro a b hab
    simp only [fourCenter, max_comm]
  · intro a b c hab hac hbc
    have h : max a.val b.val ≤ max (max a.val c.val) (max b.val c.val) := by
      apply max_le
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hh : (max a.val b.val : ℝ) ≤ max (max a.val c.val : ℕ) (max b.val c.val : ℕ) := by
      exact_mod_cast h
    unfold fourCenter
    rcases le_max_iff.mp hh with hl | hr
    · exact le_trans (mul_le_mul_of_nonneg_left hl (by norm_num)) (le_max_left _ _)
    · exact le_trans (mul_le_mul_of_nonneg_left hr (by norm_num)) (le_max_right _ _)

theorem four_label_surjective : Function.Surjective fourLabel := by
  intro i
  fin_cases i
  · exact ⟨⟨(0,1), by decide⟩, by norm_num [fourLabel]⟩
  · exact ⟨⟨(0,2), by decide⟩, by norm_num [fourLabel]⟩
  · exact ⟨⟨(0,3), by decide⟩, by norm_num [fourLabel]⟩

theorem four_height_injective : Function.Injective fourHeight := by
  intro i j hij
  apply Fin.ext
  have hh : (i.val : ℝ) = (j.val : ℝ) := by
    dsimp [fourHeight] at hij
    linarith
  exact_mod_cast hh

theorem four_level (p : TaxonPair (Fin 4)) : fourCenter p = fourHeight (fourLabel p) := by
  have hp := four_max_pos p
  have he : max p.val.1.val p.val.2.val - 1 + 1 = max p.val.1.val p.val.2.val := by omega
  unfold fourCenter fourHeight fourLabel
  exact_mod_cast congrArg (fun t : ℕ => 2 * t) he.symm

theorem four_gap (i j : Fin 3) (h : fourHeight i < fourHeight j) :
    (1 : ℝ) < fourHeight j - fourHeight i := by
  have hij : i.val < j.val := by
    have hh : (i.val : ℝ) < (j.val : ℝ) := by
      dsimp [fourHeight] at h
      linarith
    exact_mod_cast hh
  have hnat : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
  have hreal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
  dsimp [fourHeight]
  linarith

theorem four_small (p : TaxonPair (Fin 4)) : (1 : ℝ) < fourCenter p := by
  have hp := four_max_pos p
  have hh : (1 : ℝ) ≤ (max p.val.1.val p.val.2.val : ℕ) := by exact_mod_cast hp
  unfold fourCenter
  linarith

def fourSample : Fin 3 → TaxonPair (Fin 4) → ℝ := blockSample fourCenter fourLabel 1

/-- The three observations are positive ultrametrics, have the center's distance preorder,
and form an essential sample with a unique ambient median. -/
theorem four_counterexample :
    (∀ i, IsUltrametric (fourSample i)) ∧
    (∀ i, SameDistanceOrder fourCenter (fourSample i)) ∧
    Essential fourSample ∧
    (∀ x, IsMedian fourSample x ↔ ProjectivelyEqual x fourCenter) ∧
    ¬ ProjectivelyEqual fourCenter (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact block_is_ultrametric fourCenter four_ultrametric fourLabel fourHeight
      four_height_injective four_level (by norm_num) four_small four_gap i
  · intro i
    exact block_same_order fourCenter fourLabel fourHeight four_height_injective four_level
      (by norm_num) four_gap i
  · exact partition_essential fourCenter fourLabel four_label_surjective (by decide) (by norm_num)
  · intro x
    exact partition_median_iff fourCenter x fourLabel four_label_surjective (by decide) (by norm_num)
  · rintro ⟨c, hc⟩
    have h₁ := hc ⟨(0,1), by decide⟩
    have h₂ := hc ⟨(0,3), by decide⟩
    norm_num [fourCenter] at h₁ h₂
    linarith

end EssentialMedian
