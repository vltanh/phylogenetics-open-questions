module
public import RatioObstruction.Splits
public import RatioObstruction.Arithmetic

public section
namespace RatioObstruction

/-- Cancellation of the exact forced and optimal counts. -/
theorem forced_fraction (t a b : ℕ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    ((2*t*a*b:ℕ):ℝ) / ((t*a*(a+2*b):ℕ):ℝ) = 2*(b:ℝ)/((a:ℝ)+2*b) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hs : (a:ℝ)+2*b ≠ 0 := ne_of_gt (by positivity)
  push_cast
  field_simp [ne_of_gt ht',ne_of_gt ha',hs] <;> ring

/-- Every Pell pair is an admissible concrete thin, active compatible obstruction. -/
theorem pell_instances (k : ℕ) :
    @Thin 1 (pell k).1 (pell k).2 ∧
    @AllActive 1 (pell k).1 (pell k).2 ∧
    CompatibleSystem (@sourceSplit 1 (pell k).1 (pell k).2) ∧
    (∀ r : Record 1 (pell k).1 (pell k).2, Displays sourceSplit (input r)) ∧
    (0 < 4*((pell k).2:ℝ)^2-((pell k).1:ℝ)*(pell k).2-2*((pell k).1:ℝ)^2) ∧
    (((2*1*(pell k).1*(pell k).2:ℕ):ℝ) /
      ((1*(pell k).1*((pell k).1+2*(pell k).2):ℕ):ℝ) = pellRatio k) := by
  obtain ⟨ha,hb⟩ := pell_positive k
  refine ⟨thin_family _ _ _,active_family (by omega) ha hb,
    (compatible_family _ _ _).1,(compatible_family _ _ _).2,?_,?_⟩
  · rw [pell_real_invariant]; norm_num
  · simpa [pellRatio,width] using forced_fraction 1 (pell k).1 (pell k).2 (by omega) ha hb

end RatioObstruction
