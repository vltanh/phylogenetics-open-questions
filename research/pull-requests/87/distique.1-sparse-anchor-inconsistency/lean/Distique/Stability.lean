import Distique.Scores
namespace Distique
open Finset
noncomputable section

lemma nj_symm (S : Finset ℕ) (D : ℕ → ℕ → ℝ)
    (h : ∀ a b, D a b=D b a) (a b : ℕ) : nj S D a b=nj S D b a := by
  unfold nj
  rw [h a b]
  ring

lemma sum_near {S : Finset ℕ} {D E : ℕ → ℕ → ℝ} {r : ℝ}
    (h : near S D E r) {a : ℕ} (ha : a ∈ S) :
    |(∑ z ∈ S, D a z)-(∑ z ∈ S, E a z)| ≤ (S.card : ℝ)*r := by
  rw [← sum_sub_distrib]
  calc
    |∑ z ∈ S, (D a z-E a z)| ≤ ∑ z ∈ S, |D a z-E a z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ S, r := sum_le_sum fun z hz => h a ha z hz
    _ = (S.card : ℝ)*r := by simp

/-- The finite NJ score has the required explicit perturbation bound. -/
theorem nj_near {S : Finset ℕ} {D E : ℕ → ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hcard : 2 ≤ S.card) (h : near S D E r)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    |nj S D a b-nj S E a b| ≤ 3*(S.card : ℝ)*r := by
  have hcR : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
  have hc : (0 : ℝ) ≤ (S.card : ℝ)-2 := by linarith
  have hd := abs_le.mp (h a ha b hb)
  have hsa := abs_le.mp (sum_near h ha)
  have hsb := abs_le.mp (sum_near h hb)
  have hupper := mul_le_mul_of_nonneg_left hd.2 hc
  have hlower := mul_le_mul_of_nonneg_left hd.1 hc
  apply abs_le.mpr
  unfold nj
  constructor <;> nlinarith

/-- A contraction increases the entrywise error by at most a factor of 3/2. -/
theorem join_near {m : ℕ} {D E : ℕ → ℕ → ℝ} {r : ℝ}
    (hm : 4 ≤ m) (hr : 0 ≤ r) (h : near (taxa m) D E r) :
    near (joinedTaxa m) (join m D) (join m E) (3*r/2) := by
  have h0 : 0 ∈ taxa m := by simp [taxa]; omega
  have h1 : 1 ∈ taxa m := by simp [taxa]; omega
  intro a ha b hb
  have ha' := (joined_mem hm).mp ha
  have hb' := (joined_mem hm).mp hb
  by_cases hab : a=b
  · simp [join, hab]; positivity
  · by_cases han : a=2*m
    · subst a
      have hbOld : b ∈ taxa m := by simp [taxa]; omega
      have h0b := abs_le.mp (h 0 h0 b hbOld)
      have h1b := abs_le.mp (h 1 h1 b hbOld)
      have h01 := abs_le.mp (h 0 h0 1 h1)
      simp only [join, if_neg hab, ↓reduceIte]
      apply abs_le.mpr
      constructor <;> linarith
    · by_cases hbn : b=2*m
      · subst b
        have haOld : a ∈ taxa m := by simp [taxa]; omega
        have h0a := abs_le.mp (h 0 h0 a haOld)
        have h1a := abs_le.mp (h 1 h1 a haOld)
        have h01 := abs_le.mp (h 0 h0 1 h1)
        simp only [join, if_neg hab, if_neg han, ↓reduceIte]
        apply abs_le.mpr
        constructor <;> linarith
      · have haOld : a ∈ taxa m := by simp [taxa]; omega
        have hbOld : b ∈ taxa m := by simp [taxa]; omega
        simp only [join, if_neg hab, if_neg han, if_neg hbn]
        exact (h a haOld b hbOld).trans (by linarith)

lemma actual_near_base {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 < t) :
    near (taxa m) (average m t (eps m t)) (base m t (f t)) (eta m t) := by
  intro a ha b hb
  have hh := average_near_zero hm ht a ha b hb
  rw [average_zero_eq_base hm (by simpa [taxa] using ha) (by simpa [taxa] using hb)] at hh
  exact hh

lemma eta_budgets {m : ℕ} {t : ℝ} (hm : 4 ≤ m) (ht : 0 ≤ t) :
    0 ≤ eta m t ∧ 6*(2*m : ℝ)*eta m t=(3/25 : ℝ)*t ∧
      9*(2*m : ℝ)*eta m t=(9/50 : ℝ)*t := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  unfold eta
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> ring

end
end Distique
