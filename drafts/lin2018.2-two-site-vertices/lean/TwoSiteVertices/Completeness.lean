import TwoSiteVertices.Extreme

namespace TwoSiteVertices

variable {I : Type*}

lemma finite_positive_radius (S : Finset I) (g : I → ℝ) (r : ℝ)
    (hr : 0 < r) (hg : ∀ i ∈ S, 0 < g i) :
    ∃ e : ℝ, 0 < e ∧ e < r ∧ ∀ i ∈ S, e < g i := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty =>
    intro hg
    exact ⟨r / 2, by linarith, by linarith, by simp⟩
  | @insert i S hi ih =>
    intro hg
    obtain ⟨d, hd, hdr, hdi⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hgi := hg i (Finset.mem_insert_self i S)
    refine ⟨min d (g i / 2), lt_min hd (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) hdr
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (hdi j hj)

lemma min_center {p t e : ℝ} (he : 0 < e) (hg : e < |t - p|) :
    min (t - e) p + min (t + e) p = 2 * min t p := by
  rcases le_total t p with ht | ht
  · rw [abs_of_nonpos (by linarith)] at hg
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left ht]
    ring
  · rw [abs_of_nonneg (by linarith)] at hg
    rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right ht]
    ring

lemma lower_center {p L t e : ℝ} (he : 0 < e) (hg : e < |t - (L - p)|) :
    lower L p (t - e) + lower L p (t + e) = 2 * lower L p t := by
  unfold lower
  rcases le_total t (L - p) with ht | ht
  · rw [abs_of_nonpos (by linarith)] at hg
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)] at hg
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- A free coordinate in a slice supplies a nontrivial ordinary segment. -/
theorem extreme_coordinate_endpoint {p : I → ℝ} {L : ℝ} {z : Point I}
    (hz : z ∈ (intervalPolytope p L).extremePoints ℝ) (i : I) :
    z.2 i = lower L (p i) z.1 ∨ z.2 i = upper (p i) z.1 := by
  classical
  have hzP := hz.1
  by_contra h
  push_neg at h
  have hlo : lower L (p i) z.1 < z.2 i :=
    lt_of_le_of_ne (hzP.2.2 i).1 h.1.symm
  have hhi : z.2 i < upper (p i) z.1 :=
    lt_of_le_of_ne (hzP.2.2 i).2 h.2
  let e : ℝ := min (z.2 i - lower L (p i) z.1)
    (upper (p i) z.1 - z.2 i) / 2
  have he : 0 < e := by dsimp [e]; positivity
  have helo : e < z.2 i - lower L (p i) z.1 := by
    have hmin := min_le_left (z.2 i - lower L (p i) z.1)
      (upper (p i) z.1 - z.2 i)
    dsimp [e]
    linarith
  have hehi : e < upper (p i) z.1 - z.2 i := by
    have hmin := min_le_right (z.2 i - lower L (p i) z.1)
      (upper (p i) z.1 - z.2 i)
    dsimp [e]
    linarith
  let y : Point I := (z.1, fun j => if j = i then z.2 j - e else z.2 j)
  let w : Point I := (z.1, fun j => if j = i then z.2 j + e else z.2 j)
  have hy : y ∈ intervalPolytope p L := by
    refine ⟨hzP.1, hzP.2.1, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp only [y, ↓reduceIte]
      constructor <;> linarith
    · simpa [y, hj] using hzP.2.2 j
  have hw : w ∈ intervalPolytope p L := by
    refine ⟨hzP.1, hzP.2.1, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp only [w, ↓reduceIte]
      constructor <;> linarith
    · simpa [w, hj] using hzP.2.2 j
  have hseg : z ∈ openSegment ℝ y w := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Prod.ext
    · change (1 / 2 : ℝ) * z.1 + (1 / 2 : ℝ) * z.1 = z.1
      ring
    · funext j
      by_cases hj : j = i <;> simp [y, w, hj, smul_eq_mul] <;> ring
  have hyz := (mem_extremePoints_iff_left.mp hz).2 y hy w hw hseg
  have hi := congrArg (fun q : Point I => q.2 i) hyz
  simp only [y, ↓reduceIte] at hi
  linarith

lemma endpoint_corner {p : I → ℝ} {L : ℝ} {z : Point I}
    (he : ∀ i, z.2 i = lower L (p i) z.1 ∨ z.2 i = upper (p i) z.1) :
    ∃ s : I → Bool, z = corner p L z.1 s := by
  classical
  let s : I → Bool := fun i => decide (z.2 i = upper (p i) z.1)
  refine ⟨s, Prod.ext rfl ?_⟩
  funext i
  by_cases hi : z.2 i = upper (p i) z.1
  · simp [corner, s, hi]
  · have hlo := (he i).resolve_right hi
    simp [corner, s, hi, hlo]

/-- If no selected endpoint bends, the corner moves linearly through a
nontrivial interval of t-values, and therefore cannot be extreme. -/
theorem extreme_corner_has_hinge [Fintype I] {p : I → ℝ} {L t : ℝ}
    (hp : interiorLevels p L) (ht : 0 < t ∧ t < L) (s : I → Bool)
    (hz : corner p L t s ∈ (intervalPolytope p L).extremePoints ℝ) :
    ∃ i, t = hingeTime p L i s := by
  classical
  by_contra hh
  push_neg at hh
  obtain ⟨e, he, her, heg⟩ := finite_positive_radius Finset.univ
    (fun i => |t - hingeTime p L i s|) (min t (L - t))
    (lt_min ht.1 (by linarith))
    (fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hh i)))
  have het : e < t := lt_of_lt_of_le her (min_le_left _ _)
  have heL : e < L - t := lt_of_lt_of_le her (min_le_right _ _)
  let y := corner p L (t - e) s
  let w := corner p L (t + e) s
  have hy : y ∈ intervalPolytope p L := corner_mem hp ⟨by linarith, by linarith⟩ s
  have hw : w ∈ intervalPolytope p L := corner_mem hp ⟨by linarith, by linarith⟩ s
  have hseg : corner p L t s ∈ openSegment ℝ y w := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Prod.ext
    · change (1 / 2 : ℝ) * (t - e) + (1 / 2 : ℝ) * (t + e) = t
      ring
    · funext i
      have hi := heg i (Finset.mem_univ i)
      cases hs : s i
      · have hi' : e < |t - (L - p i)| := by simpa [hingeTime, hs] using hi
        have hc := lower_center he hi'
        change (1 / 2 : ℝ) * (y.2 i) + (1 / 2 : ℝ) * (w.2 i) =
          (corner p L t s).2 i
        simp only [y, w, corner, hs, Bool.false_eq_true, ↓reduceIte]
        linarith
      · have hi' : e < |t - p i| := by simpa [hingeTime, hs] using hi
        have hc := min_center he hi'
        change (1 / 2 : ℝ) * (y.2 i) + (1 / 2 : ℝ) * (w.2 i) =
          (corner p L t s).2 i
        simp only [y, w, corner, hs, ↓reduceIte, upper]
        linarith
  have hyz := (mem_extremePoints_iff_left.mp hz).2 y hy w hw hseg
  have htime := congrArg Prod.fst hyz
  change t - e = t at htime
  linarith

lemma hinge_time_interior {p : I → ℝ} {L : ℝ}
    (hp : interiorLevels p L) (i : I) (s : I → Bool) :
    0 < hingeTime p L i s ∧ hingeTime p L i s < L := by
  have hi := hp i
  cases hs : s i <;> simp only [hingeTime, hs, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

/-- Complete characterization, including an empty middle-coordinate type. -/
theorem extreme_iff_list [Fintype I] {p : I → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : interiorLevels p L) (z : Point I) :
    z ∈ (intervalPolytope p L).extremePoints ℝ ↔ z ∈ vertexList p L := by
  classical
  constructor
  · intro hz
    have hzP := hz.1
    by_cases hzero : z.1 = 0
    · have hz0 : z = lowerTip := by
        apply Prod.ext hzero
        funext i
        have hi := interval_bounds hzP i
        change z.2 i = 0
        linarith
      simp [vertexList, hz0]
    by_cases htop : z.1 = L
    · have hzL : z = upperTip p L := by
        apply Prod.ext htop
        funext i
        have hi := interval_bounds hzP i
        change z.2 i = p i
        linarith
      simp [vertexList, hzL]
    have ht : 0 < z.1 ∧ z.1 < L :=
      ⟨lt_of_le_of_ne hzP.1 (Ne.symm hzero), lt_of_le_of_ne hzP.2.1 htop⟩
    obtain ⟨s, hs⟩ := endpoint_corner (fun i => extreme_coordinate_endpoint hz i)
    have hcorner : corner p L z.1 s ∈ (intervalPolytope p L).extremePoints ℝ := by
      rw [← hs]
      exact hz
    obtain ⟨i, hi⟩ := extreme_corner_has_hinge hp ht s hcorner
    have hg : hingeVertex p L (i, s) = z := by
      unfold hingeVertex
      rw [← hi, ← hs]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, hg⟩))
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact lower_tip_extreme hL hp
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact upper_tip_extreme hL hp
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
    exact hinged_corner_extreme hp (hinge_time_interior hp i s) s ⟨i, rfl⟩

end TwoSiteVertices
