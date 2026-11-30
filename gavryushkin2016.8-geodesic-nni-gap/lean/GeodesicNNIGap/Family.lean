import GeodesicNNIGap.Trees
import GeodesicNNIGap.Crossings

noncomputable section

namespace GeodesicNNIGap

private theorem two_power_pair_lt {i j l : ℕ} (hij : i < j) (hjl : j < l) :
    (2:ℝ)^i + 2^j < 2^l := by
  have hi : (2:ℝ)^i < 2^j := pow_lt_pow_right₀ (by norm_num) hij
  have hl : (2:ℝ)^(j+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (2:ℝ)^i+2^j < 2*2^j := by linarith
    _ = 2^(j+1) := by rw [pow_succ]; ring
    _ ≤ 2^l := hl

/-- Distinct two-term binary sums give distinct rational collision times. -/
theorem two_power_pair_unique {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : (2:ℝ)^i + 2^j = 2^k + 2^l) : i=k ∧ j=l := by
  have hjl : j=l := by
    rcases lt_trichotomy j l with hlt | he | hgt
    · have hx := two_power_pair_lt hij hlt
      have hy : (0:ℝ) ≤ 2^k := by positivity
      linarith
    · exact he
    · have hx := two_power_pair_lt hkl hgt
      have hy : (0:ℝ) ≤ 2^i := by positivity
      linarith
  refine ⟨?_, hjl⟩
  rw [hjl] at h
  have hp : (2:ℝ)^i = 2^k := by linarith
  exact (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective hp

def powerStart {m : ℕ} (i : Fin m) : ℝ := 2^(i.val+1)
def powerEnd {m : ℕ} (i : Fin m) : ℝ := 4^(m+1)-(powerStart i)^2

theorem power_start_strictMono (m : ℕ) : StrictMono (@powerStart m) := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hij 1)

theorem power_end_positive (m : ℕ) (i : Fin m) : 0 < powerEnd i := by
  have he : (powerStart i)^2 = (4:ℝ)^(i.val+1) := by
    unfold powerStart
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  unfold powerEnd
  rw [he]
  exact sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))


theorem power_start_positive {m : ℕ} (i : Fin m) : 0 < powerStart i := by
  unfold powerStart
  positivity

theorem power_start_below {m : ℕ} (i : Fin m) : powerStart i < (4:ℝ)^(m+1) := by
  have he : (4:ℝ)^(m+1) = (2:ℝ)^(2*(m+1)) := by
    rw [pow_mul]
    norm_num
  rw [he]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem power_end_below {m : ℕ} (i : Fin m) : powerEnd i < (4:ℝ)^(m+1) := by
  have hi := power_start_positive i
  unfold powerEnd
  nlinarith

theorem power_end_strictAnti (m : ℕ) : StrictAnti (@powerEnd m) := by
  intro i j hij
  have h := power_start_strictMono m hij
  have hi : 0 < powerStart i := by unfold powerStart; positivity
  have hj : 0 < powerStart j := by unfold powerStart; positivity
  unfold powerEnd
  nlinarith


/-- The explicit family fits the fixed unit height cap after one scaling. -/
theorem normalized_power_times {m : ℕ} (i : Fin m) :
    0 < powerStart i / (4:ℝ)^(m+1) ∧ powerStart i / (4:ℝ)^(m+1) < 1 ∧
    0 < powerEnd i / (4:ℝ)^(m+1) ∧ powerEnd i / (4:ℝ)^(m+1) < 1 := by
  have hM : (0:ℝ) < 4^(m+1) := by positivity
  exact ⟨div_pos (power_start_positive i) hM,
    (div_lt_one hM).mpr (power_start_below i),
    div_pos (power_end_positive m i) hM,
    (div_lt_one hM).mpr (power_end_below i)⟩

theorem power_crossing_formula {m : ℕ} (i j : Fin m) (hij : i < j) :
    pairTime powerStart powerEnd (i,j) = 1/(1+powerStart i+powerStart j) := by
  have hp := power_start_strictMono m hij
  have hi : 0 < powerStart i := by unfold powerStart; positivity
  have hj : 0 < powerStart j := by unfold powerStart; positivity
  have hd : 1+powerStart i+powerStart j ≠ 0 := by positivity
  have hn : powerStart j-powerStart i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  have hden : powerStart j-powerStart i+(powerEnd i-powerEnd j) =
      (powerStart j-powerStart i)*(1+powerStart i+powerStart j) := by
    unfold powerEnd
    ring
  unfold pairTime crossing
  rw [hden]
  field_simp [hd, hn] <;> ring

/-- Every inverted pair is a distinct isolated event in the explicit family. -/
theorem power_crossings_injective (m : ℕ) :
    Set.InjOn (pairTime (@powerStart m) powerEnd)
      (↑(inversions (@powerEnd m)) : Set (Fin m × Fin m)) := by
  intro p hp q hq h
  have hp' := (Finset.mem_filter.mp hp).2.1
  have hq' := (Finset.mem_filter.mp hq).2.1
  rw [power_crossing_formula p.1 p.2 hp', power_crossing_formula q.1 q.2 hq'] at h
  have hdenp : 1+powerStart p.1+powerStart p.2 ≠ 0 := by
    unfold powerStart; positivity
  have hdenq : 1+powerStart q.1+powerStart q.2 ≠ 0 := by
    unfold powerStart; positivity
  have he := (div_eq_div_iff hdenp hdenq).mp h
  have hs : powerStart p.1+powerStart p.2 = powerStart q.1+powerStart q.2 := by linarith
  have hpair := two_power_pair_unique
    (Nat.add_lt_add_right hp' 1) (Nat.add_lt_add_right hq' 1) hs
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem power_event_count (m : ℕ) :
    ((inversions (@powerEnd m)).image (pairTime powerStart powerEnd)).card = m.choose 2 := by
  rw [simple_event_count _ _ (power_crossings_injective m)]
  exact inversion_count_reverse powerEnd (power_end_strictAnti m)

/-- A linear factor gap, with a matching order upper bound from cluster separation. -/
theorem reversal_ratio_bounds (k : ℕ) :
    ((k:ℝ)+2)/4 ≤ ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ∧
      ((k+2).choose 2 : ℝ)/(reversalDistance k : ℝ) ≤ ((k:ℝ)+2)/2 := by
  obtain ⟨hlo, hhi⟩ := reversal_distance_bounds k
  have hlo' : (k:ℝ)+1 ≤ (reversalDistance k : ℝ) := by exact_mod_cast hlo
  have hhi' : (reversalDistance k : ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast hhi
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : (0:ℝ) < reversalDistance k := by linarith
  rw [Nat.cast_choose_two]
  push_cast
  constructor
  · apply (le_div_iff₀ hpos).mpr
    have hm := mul_le_mul_of_nonneg_left hhi' (show (0:ℝ) ≤ (k:ℝ)+2 by linarith)
    nlinarith
  · apply (div_le_iff₀ hpos).mpr
    have hm := mul_le_mul_of_nonneg_left hlo' (show (0:ℝ) ≤ (k:ℝ)+2 by linarith)
    nlinarith

theorem reversal_shortcut_is_strict (k : ℕ) (hk : 2 ≤ k) :
    reversalDistance k < (k+2).choose 2 := by
  have hhi := (reversal_distance_bounds k).2
  have hr : (2*k+1:ℕ) < (k+2).choose 2 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hprod : (0:ℝ) < (k:ℝ)*((k:ℝ)-1) := mul_pos (by linarith) (by linarith)
    have hc : ((k+2).choose 2 : ℝ) = ((k:ℝ)+2)*((k:ℝ)+1)/2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    have h : (2:ℝ)*(k:ℝ)+1 < ((k+2).choose 2 : ℝ) := by rw [hc]; nlinarith
    exact_mod_cast h
  exact lt_of_le_of_lt hhi hr

end GeodesicNNIGap
