module

public import QuartetCalibration.Geometry

@[expose] public section

open scoped NNReal

namespace QuartetCalibration

/-- A small algebraic form of the nonnegative Cauchy theorem. -/
theorem nnreal_additive_linear (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  let h : ℝ≥0 →+ ℝ≥0 := { toFun := f, map_zero' := h0, map_add' := ha }
  have hm : Monotone h := by
    intro a b hab
    obtain ⟨z, rfl⟩ := exists_add_of_le hab
    rw [map_add]
    exact le_add_of_nonneg_right zero_le
  have hr (q : ℚ≥0) : h (q : ℝ≥0) = h 1 * (q : ℝ≥0) := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using
      (map_nnratCast_smul h ℝ≥0 ℝ≥0 q (1 : ℝ≥0))
  have hd {a b : ℝ≥0} (hab : a < b) :
      ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
    obtain ⟨q, hq, hqa, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn a b).mp hab
    let t : ℚ≥0 := ⟨q, hq⟩
    have he : (t : ℝ≥0) = Real.toNNReal (q : ℝ) := by
      apply Subtype.ext
      change (q : ℝ) = max (q : ℝ) 0
      exact (max_eq_left (Rat.cast_nonneg.mpr hq)).symm
    exact ⟨t, by simpa only [he] using hqa, by simpa only [he] using hqb⟩
  intro x
  change h x = h 1 * x
  by_cases hz : h 1 = 0
  · obtain ⟨m, hmgt⟩ := exists_nat_gt x
    have he : h (m : ℝ≥0) = 0 := by simpa [hz] using hr (m : ℚ≥0)
    have hx := hm hmgt.le
    rw [he] at hx
    simp only [hz, zero_mul]
    exact le_antisymm hx zero_le
  · have hc : 0 < h 1 := pos_iff_ne_zero.mpr hz
    apply le_antisymm
    · by_contra hx
      have hx' : x < h x / h 1 := (lt_div_iff₀ hc).mpr (by
        simpa only [mul_comm] using lt_of_not_ge hx)
      obtain ⟨q, hqx, hqf⟩ := hd hx'
      have hlow := hm hqx.le
      rw [hr] at hlow
      have hu : h 1 * (q : ℝ≥0) < h x := by
        simpa only [mul_comm] using (lt_div_iff₀ hc).mp hqf
      exact (not_lt_of_ge hlow) hu
    · by_contra hx
      have hx' : h x / h 1 < x := (div_lt_iff₀ hc).mpr (by
        simpa only [mul_comm] using lt_of_not_ge hx)
      obtain ⟨q, hqf, hqx⟩ := hd hx'
      have hu := hm hqx.le
      rw [hr] at hu
      have hl : h x < h 1 * (q : ℝ≥0) := by
        simpa only [mul_comm] using (div_lt_iff₀ hc).mp hqf
      exact (not_lt_of_ge hu) hl

theorem preservation_identity {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (hF : Preserves F) (w : Split n → ℝ≥0) (q : Quartet n) :
    F q (profile w q) = profile (fun s => F (corner s) (w s)) q := by
  obtain ⟨v, hv⟩ := hF w
  have hcoef (s : Split n) : v s = F (corner s) (w s) := by
    simpa only [profile_corner] using hv (corner s)
  calc
    F q (profile w q) = profile v q := (hv q).symm
    _ = profile (fun s => F (corner s) (w s)) q := by
      simp only [profile]
      apply Finset.sum_congr rfl
      intro s _
      exact hcoef s

theorem calibration_on_split {n : ℕ} (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (q : Quartet n)
    (hd : displays s q) (x : ℝ≥0) : F q x = F (corner s) x := by
  have h := preservation_identity F hF (spike s x) q
  have he : (fun t => F (corner t) (spike s x t)) = spike s (F (corner s) x) := by
    funext t
    by_cases ht : t = s
    · subst t; simp [spike]
    · simp [spike, ht, h0 (corner t)]
  rw [he, profile_spike, profile_spike, ite_eq_left hd, ite_eq_left hd] at h
  exact h

theorem common_corner {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (s : Split n) (x : ℝ≥0) :
    F (corner s) x = F (corner (baseSplit hn)) x := by
  have ho (u v : Split n) (q : Quartet n)
      (hu : displays u q) (hv : displays v q) : F (corner u) x = F (corner v) x :=
    (calibration_on_split F h0 hF u q hu x).symm.trans
      (calibration_on_split F h0 hF v q hv x)
  rcases overlap_to_base hn s with ⟨q, hs, hb⟩ | ⟨t, q, r, hs, ht, htr, hb⟩
  · exact ho s (baseSplit hn) q hs hb
  · exact (ho s t q hs ht).trans (ho t (baseSplit hn) r htr hb)

theorem common_active {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (q : Quartet n)
    (hq : ∃ s : Split n, displays s q) (x : ℝ≥0) :
    F q x = F (corner (baseSplit hn)) x := by
  obtain ⟨s, hs⟩ := hq
  exact (calibration_on_split F h0 hF s q hs x).trans (common_corner hn F h0 hF s x)

theorem common_additive {n : ℕ} (hn : 5 ≤ n) (F : Quartet n → ℝ≥0 → ℝ≥0)
    (h0 : ZeroFixing F) (hF : Preserves F) (x y : ℝ≥0) :
    F (corner (baseSplit hn)) (x + y) =
      F (corner (baseSplit hn)) x + F (corner (baseSplit hn)) y := by
  let s := baseSplit hn
  let t := wrapSplit hn
  let q := sharedQuartet hn
  have hne : s ≠ t := base_ne_wrap hn
  have hs : displays s q := (shared_displays hn).1
  have ht : displays t q := (shared_displays hn).2
  let w := fun r => spike s x r + spike t y r
  have hw : profile w q = x + y := by
    simp [w, profile_add, profile_spike, hs, ht]
  have he : (fun r => F (corner r) (w r)) =
      (fun r => spike s (F (corner s) x) r + spike t (F (corner t) y) r) := by
    funext r
    by_cases hrs : r = s
    · subst r; simp [w, spike, hne]
    · by_cases hrt : r = t
      · subst r; simp [w, spike, Ne.symm hne]
      · simp [w, spike, hrs, hrt, h0 (corner r)]
  have hi := preservation_identity F hF w q
  rw [hw, he, profile_add, profile_spike, profile_spike, ite_eq_left hs, ite_eq_left ht] at hi
  rw [common_active hn F h0 hF q ⟨s, hs⟩ (x + y),
    common_corner hn F h0 hF t y] at hi
  exact hi

/-- Main classification, for every number of taxa at least five, with no regularity assumption. -/
theorem calibration_rigidity {n : ℕ} (hn : 5 ≤ n)
    (F : Quartet n → ℝ≥0 → ℝ≥0) (h0 : ZeroFixing F) :
    Preserves F ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → ∀ x : ℝ≥0, F q x = c * x := by
  constructor
  · intro hF
    let f := F (corner (baseSplit hn))
    refine ⟨f 1, ?_⟩
    intro q hq x
    rw [common_active hn F h0 hF q hq x]
    exact nnreal_additive_linear f (h0 _) (common_additive hn F h0 hF) x
  · rintro ⟨c, hc⟩ w
    refine ⟨fun s => c * w s, ?_⟩
    intro q
    by_cases hq : ∃ s : Split n, displays s q
    · rw [profile_mul, hc q hq]
    · rw [profile_zero_of_inactive q hq, profile_zero_of_inactive q hq, h0 q]

theorem uniform_preserves_four (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) :
    Preserves (n := 4) (fun _ => f) := by
  intro w
  refine ⟨fun s => f (w s), ?_⟩
  intro q
  by_cases he : support q = ∅
  · simp [profile, he, h0]
  · obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp he
    have hsingle : support q = {s} := by
      ext t
      constructor
      · intro ht
        have hts := Finset.card_le_one.mp (four_support_sparse q) t ht s hs
        simpa only [Finset.mem_singleton] using hts
      · intro ht
        simpa only [Finset.mem_singleton.mp ht] using hs
    simp [profile, hsingle]

theorem diagonal_rigidity {n : ℕ} (hn : 5 ≤ n) (d : Quartet n → ℝ≥0) :
    Preserves (fun q x => d q * x) ↔ ∃ c : ℝ≥0, ∀ q : Quartet n,
      (∃ s : Split n, displays s q) → d q = c := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := (calibration_rigidity hn (fun q x => d q * x)
      (by intro q; simp)).mp hp
    exact ⟨c, fun q hq => by simpa using hc q hq 1⟩
  · rintro ⟨c, hc⟩
    apply (calibration_rigidity hn (fun q x => d q * x) (by intro q; simp)).mpr
    exact ⟨c, fun q hq x => by rw [hc q hq]⟩

theorem square_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x ^ 2) := by
  intro hp
  obtain ⟨c, hc⟩ := (calibration_rigidity hn (fun _ x => x ^ 2)
    (by intro q; simp)).mp hp
  let q := corner (baseSplit hn)
  have hq : ∃ s : Split n, displays s q :=
    ⟨baseSplit hn, (displays_corner_iff _ _).mpr rfl⟩
  have hc1 := hc q hq 1
  have hce : c = 1 := by simpa using hc1.symm
  have hc2 := hc q hq 2
  norm_num [hce] at hc2

theorem saturation_fails {n : ℕ} (hn : 5 ≤ n) :
    ¬Preserves (n := n) (fun _ x => x / (1 + x)) := by
  intro hp
  obtain ⟨c, hc⟩ := (calibration_rigidity hn (fun _ x => x / (1 + x))
    (by intro q; simp)).mp hp
  let q := corner (baseSplit hn)
  have hq : ∃ s : Split n, displays s q :=
    ⟨baseSplit hn, (displays_corner_iff _ _).mpr rfl⟩
  have hc1 := hc q hq 1
  have hce : c = 1 / 2 := by norm_num at hc1 ⊢; exact hc1.symm
  have hc2 := hc q hq 2
  norm_num [hce] at hc2

theorem weighted_loss_identifies {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) : loss β (profile u) w = 0 ↔ w = u := by
  constructor
  · intro hz
    have hterms : ∀ q : Quartet n,
        β q * ((profile w q : ℝ) - profile u q) ^ 2 = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun q (_ : q ∈ (Finset.univ : Finset (Quartet n))) =>
          mul_nonneg (hβ q) (sq_nonneg ((profile w q : ℝ) - profile u q)))).mp hz
      exact fun q => hh q (Finset.mem_univ q)
    funext s
    have h := hterms (corner s)
    rw [profile_corner, profile_corner] at h
    have he : ((w s : ℝ) - u s) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (ne_of_gt (hcorner s))
    have hv : (w s : ℝ) = u s := by nlinarith [sq_nonneg ((w s : ℝ) - u s)]
    exact Subtype.ext hv
  · rintro rfl
    simp [loss]

theorem loss_nonneg {n : ℕ} (β : Quartet n → ℝ) (hβ : ∀ q, 0 ≤ β q)
    (y : Quartet n → ℝ≥0) (w : Split n → ℝ≥0) : 0 ≤ loss β y w := by
  exact Finset.sum_nonneg (fun q _ => mul_nonneg (hβ q) (sq_nonneg _))

theorem weighted_loss_minimizer {n : ℕ} (β : Quartet n → ℝ)
    (hβ : ∀ q, 0 ≤ β q) (hcorner : ∀ s : Split n, 0 < β (corner s))
    (u w : Split n → ℝ≥0) :
    (∀ v : Split n → ℝ≥0, loss β (profile u) w ≤ loss β (profile u) v) ↔ w = u := by
  constructor
  · intro hmin
    have hle : loss β (profile u) w ≤ 0 := by simpa [loss] using hmin u
    have hzero := le_antisymm hle (loss_nonneg β hβ (profile u) w)
    exact (weighted_loss_identifies β hβ hcorner u w).mp hzero
  · intro hw v
    subst w
    have hle := loss_nonneg β hβ (profile u) v
    simpa [loss] using hle

end QuartetCalibration
