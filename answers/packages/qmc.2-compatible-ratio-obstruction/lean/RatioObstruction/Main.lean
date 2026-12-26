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

/-- Each decision pays for its own losses. -/
theorem decision_share (S V D : ℝ) (h : 2 * V + D = 0 ∨
    2 * (2 * V + D) ≤ 4 * S + 2 * V + 2 * D)
    (hD : 0 ≤ D) (hS : 0 ≤ S) : S + V ≤ 3 * S := by
  rcases h with h | h <;> linarith

/-- Color averaging separates the mean and contrast energies of a cut. -/
theorem color_energy (r s t gu bu gv bv : ℝ) (hs : s * (r + 1) = r - 1) :
    gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv)) =
      (gu-2*bu) - (r-2)*bu - s*(gv-2*bv) - (r-2)*bv := by
  linear_combination (2*t-2*bv) * hs

/-- Symmetry cancels the anchor terms. The correction accounts for distinct draws. -/
theorem sibling_energy (a b z A B c : ℝ) :
    ((2*(A+B+(a-b)^2) + 2*(A+(a-z)^2) - 2*(2*A*(1+c)+B+(b-z)^2)) +
     (2*(B+A+(b-a)^2) + 2*(B+(b-z)^2) - 2*(2*B*(1+c)+A+(a-z)^2))) / 2 =
       2*(a-b)^2 - 2*c*(A+B) := by ring

/-- Disjoint levels consume a bounded variance budget. -/
theorem variance_budget (d : ℕ) (V e : ℕ → ℝ)
    (h : ∀ i < d, e i = 8 * (V i - V (i+1))) (hv : 0 ≤ V d) :
    ∑ i ∈ Finset.range d, e i ≤ 8 * V 0 := by
  have aux (k : ℕ) (hk : k ≤ d) :
      ∑ i ∈ Finset.range k, e i = 8 * (V 0 - V k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), h k (by omega)]
      ring
  rw [aux d le_rfl]
  linarith

/-- Strict spectral bounds certify the maximum and identify all equality cases. -/
theorem sharp_certificate (r s a b gu bu gv bv t : ℝ)
    (hs : s*(r+1) = r-1) (hp : 0 < s) (ha : a < r-2) (hb : s*b < r-2)
    (hu : gu-2*bu ≤ a*bu) (hv : -(b*bv) ≤ gv-2*bv)
    (pu : 0 ≤ bu) (pv : 0 ≤ bv)
    (hcut : 0 ≤ gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv))) :
    bu = 0 ∧ bv = 0 := by
  rw [color_energy r s t gu bu gv bv hs] at hcut
  have hv' := mul_le_mul_of_nonneg_left hv hp.le
  have h1 := mul_le_mul_of_nonneg_right ha.le pu
  have h2 := mul_le_mul_of_nonneg_right hb.le pv
  constructor
  · by_contra h
    have p := mul_lt_mul_of_pos_right ha (lt_of_le_of_ne pu (Ne.symm h))
    linarith
  · by_contra h
    have p := mul_lt_mul_of_pos_right hb (lt_of_le_of_ne pv (Ne.symm h))
    linarith

/-- A rational parameter realizes an arbitrarily small excess over one third. -/
theorem third_limit (k : ℕ) (hk : 0 < k) :
    let r := 2 + 1/(k:ℝ)
    let s := ((k:ℝ)+1)/(3*k+1)
    s*(r+1) = r-1 ∧ 1/3 < s ∧ s < 1/3 + 1/(k:ℝ) ∧
    8/(9*(k:ℝ)) < r-2 ∧ s*(4/(9*(k:ℝ))) < r-2 := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

end RatioObstruction
