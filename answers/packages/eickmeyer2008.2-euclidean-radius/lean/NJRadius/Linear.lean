import NJRadius.Defs

namespace NJRadius

lemma normSq_nonneg {n : ℕ} (e : Data n) : 0 ≤ normSq e := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_add {n : ℕ} (a : Vec n) (x y : Data n) :
    dot a (fun i => x i + y i) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sum {n : ℕ} (a : Vec n) (s : Finset ℕ)
    (c : ℕ → ℝ) (f : ℕ → Vec n) :
    dot a (fun i => ∑ u ∈ s, c u * (f u i : ℝ)) =
      ∑ u ∈ s, c u * (qdot a (f u) : ℝ) := by
  simp only [dot, qdot, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma dot_model {n : ℕ} (a : Vec n) (splits : List ℕ)
    (l p : ℕ → ℝ) :
    dot a (model n splits l p) =
      (∑ u ∈ Finset.range n, p u * (qdot a (pendant n u) : ℝ)) +
      ∑ t ∈ Finset.range splits.length,
        l t * (qdot a (splitVector n (splits.getD t 0)) : ℝ) := by
  unfold model
  rw [dot_add, dot_sum, dot_sum]

lemma certificate_nonpos {n : ℕ} (h : Trace) (w : Weights) (x : Data n)
    (hw : ∀ j : Fin (traceRows (initialState n) h).length, 0 ≤ weightAt w j)
    (hx : admissible n h x) : dot (certificateForm n h w) x ≤ 0 := by
  have heq : dot (certificateForm n h w) x =
      -∑ j : Fin (traceRows (initialState n) h).length,
        (weightAt w j : ℝ) * dot ((traceRows (initialState n) h)[j]) x := by
    simp only [dot, certificateForm, Rat.cast_neg, Rat.cast_sum, Rat.cast_mul,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [heq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast hw j) (hx j))

/-- The real separation step, proved by one nonnegative sum of squares. -/
theorem separation {n : ℕ} (a : Vec n) (e : Data n) (g r : ℝ)
    (hg : 0 ≤ g) (ha : 0 < (qdot a a : ℝ))
    (hgap : dot a e ≤ -g) (hr : r * (qdot a a : ℝ) ≤ g ^ 2) :
    r ≤ normSq e := by
  let h : ℝ := qdot a a
  have hh : 0 < h := ha
  have hs := normSq_nonneg (fun i => h * e i + g * (a i : ℝ))
  have hid : normSq (fun i => h * e i + g * (a i : ℝ)) =
      h * (h * normSq e + 2 * g * dot a e + g ^ 2) := by
    have hhdef : (∑ i, (a i : ℝ) ^ 2) = h := by
      simp [h, qdot, pow_two]
    calc
      normSq (fun i => h * e i + g * (a i : ℝ)) =
          h ^ 2 * normSq e + (2 * h * g) * dot a e +
            g ^ 2 * (∑ i, (a i : ℝ) ^ 2) := by
        simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = h * (h * normSq e + 2 * g * dot a e + g ^ 2) := by
        rw [hhdef]
        ring
  rw [hid] at hs
  have hb : 0 ≤ h * normSq e + 2 * g * dot a e + g ^ 2 :=
    (mul_nonneg_iff_of_pos_left hh).mp hs
  have hd := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * g by positivity)
  have hsq : g ^ 2 ≤ h * normSq e := by nlinarith
  have hprod : h * r ≤ h * normSq e := by
    calc
      h * r = r * h := mul_comm _ _
      _ ≤ g ^ 2 := hr
      _ ≤ h * normSq e := hsq
  exact le_of_mul_le_mul_left hprod hh

/-- Every rational certificate excludes its actual NJ trace below its bound. -/
theorem certificate_lower_bound {n : ℕ} (splits : List ℕ) (r : ℚ)
    (h : Trace) (w : Weights) (l p : ℕ → ℝ) (e : Data n)
    (hc : Certificate n splits r h w)
    (hl : ∀ t ∈ Finset.range splits.length, 1 ≤ l t)
    (hrun : admissible n h (fun i => model n splits l p i + e i)) :
    (r : ℝ) ≤ normSq e := by
  let a := certificateForm n h w
  rcases hc with ⟨hw, hp, he, hg, hn, hb⟩
  have hmodel : (gap n splits a : ℝ) ≤ dot a (model n splits l p) := by
    rw [dot_model]
    have hz : (∑ u ∈ Finset.range n, p u * (qdot a (pendant n u) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [hp u hu]
      simp
    rw [hz, zero_add]
    simp only [gap, Rat.cast_sum]
    apply Finset.sum_le_sum
    intro t ht
    have hnon : (0 : ℝ) ≤ (qdot a (splitVector n (splits.getD t 0)) : ℝ) := by
      exact_mod_cast he t ht
    simpa using mul_le_mul_of_nonneg_right (hl t ht) hnon
  have hrnon := certificate_nonpos h w _ hw hrun
  rw [dot_add] at hrnon
  have herr : dot a e ≤ -(gap n splits a : ℝ) := by linarith
  apply separation a e (gap n splits a : ℝ) (r : ℝ)
  · exact le_of_lt (by exact_mod_cast hg)
  · exact_mod_cast hn
  · exact herr
  · exact_mod_cast hb

end NJRadius
