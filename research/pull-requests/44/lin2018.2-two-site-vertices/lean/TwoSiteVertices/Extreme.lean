import TwoSiteVertices.Defs

namespace TwoSiteVertices

variable {I : Type*}

lemma interval_bounds {p : I → ℝ} {L : ℝ} {z : Point I}
    (hz : z ∈ intervalPolytope p L) (i : I) :
    0 ≤ z.2 i ∧ z.2 i ≤ z.1 ∧ z.1 - L + p i ≤ z.2 i ∧ z.2 i ≤ p i := by
  have hi := hz.2.2 i
  simp only [lower, upper, max_le_iff, le_min_iff] at hi
  tauto

lemma lower_le_upper {p L t : ℝ} (hp : 0 ≤ p ∧ p ≤ L)
    (ht : 0 ≤ t ∧ t ≤ L) : lower L p t ≤ upper p t := by
  simp only [lower, upper, max_le_iff, le_min_iff]
  constructor <;> constructor <;> linarith

lemma lower_lt_upper {p L t : ℝ} (hp : 0 < p ∧ p < L)
    (ht : 0 < t ∧ t < L) : lower L p t < upper p t := by
  simp only [lower, upper, max_lt_iff, lt_min_iff]
  constructor <;> constructor <;> linarith

theorem corner_mem {p : I → ℝ} {L t : ℝ}
    (hp : interiorLevels p L) (ht : 0 ≤ t ∧ t ≤ L) (s : I → Bool) :
    corner p L t s ∈ intervalPolytope p L := by
  refine ⟨ht.1, ht.2, ?_⟩
  intro i
  have hi := lower_le_upper ⟨(hp i).1.le, (hp i).2.le⟩ ht
  cases hs : s i <;> simp [corner, hs, hi]

lemma weighted_le_eq {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hu : u ≤ c) (hv : v ≤ c) (he : a * u + b * v = c) :
    u = c := by
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hv' : 0 ≤ b * (c - v) := mul_nonneg hb.le (sub_nonneg.mpr hv)
  by_contra h
  have hu' : 0 < a * (c - u) := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hu h))
  nlinarith

lemma weighted_ge_eq {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hu : c ≤ u) (hv : c ≤ v) (he : a * u + b * v = c) :
    u = c := by
  have h := weighted_le_eq ha hb hab (neg_le_neg hu) (neg_le_neg hv)
    (show a * (-u) + b * (-v) = -c by nlinarith [he])
  linarith

theorem lower_tip_extreme {p : I → ℝ} {L : ℝ} (hL : 0 < L)
    (hp : interiorLevels p L) :
    lowerTip ∈ (intervalPolytope p L).extremePoints ℝ := by
  apply Set.mem_extremePoints_iff_left.mpr
  have hm : lowerTip ∈ intervalPolytope p L := by
    refine ⟨le_rfl, hL.le, ?_⟩
    intro i
    simp [lowerTip, lower, upper, (hp i).1.le, (hp i).2.le, sub_add_eq_add_sub,
      show -L + p i ≤ 0 by linarith [(hp i).2]]
  refine ⟨hm, ?_⟩
  intro y hy w hw hseg
  rcases hseg with ⟨a, b, ha, hb, hab, he⟩
  have ht := congrArg Prod.fst he
  change a * y.1 + b * w.1 = 0 at ht
  have hyt : y.1 = 0 := weighted_ge_eq ha hb hab hy.1 hw.1 ht
  apply Prod.ext hyt
  funext i
  have hi := interval_bounds hy i
  change y.2 i = 0
  linarith

theorem upper_tip_extreme {p : I → ℝ} {L : ℝ} (hL : 0 < L)
    (hp : interiorLevels p L) :
    upperTip p L ∈ (intervalPolytope p L).extremePoints ℝ := by
  apply Set.mem_extremePoints_iff_left.mpr
  have hm : upperTip p L ∈ intervalPolytope p L := by
    refine ⟨hL.le, le_rfl, ?_⟩
    intro i
    simp [upperTip, lower, upper, (hp i).1.le, (hp i).2.le]
  refine ⟨hm, ?_⟩
  intro y hy w hw hseg
  rcases hseg with ⟨a, b, ha, hb, hab, he⟩
  have ht := congrArg Prod.fst he
  change a * y.1 + b * w.1 = L at ht
  have hyt : y.1 = L := weighted_le_eq ha hb hab hy.2.1 hw.2.1 ht
  apply Prod.ext hyt
  funext i
  have hi := interval_bounds hy i
  change y.2 i = p i
  linarith

/-- Every box corner at one of its selected endpoint hinges is an ordinary
extreme point, not merely a tropical generator. -/
theorem hinged_corner_extreme {p : I → ℝ} {L t : ℝ}
    (hp : interiorLevels p L) (ht : 0 < t ∧ t < L)
    (s : I → Bool) (hh : ∃ i, t = hingeTime p L i s) :
    corner p L t s ∈ (intervalPolytope p L).extremePoints ℝ := by
  apply Set.mem_extremePoints_iff_left.mpr
  refine ⟨corner_mem hp ⟨ht.1.le, ht.2.le⟩ s, ?_⟩
  intro y hy w hw hseg
  rcases hseg with ⟨a, b, ha, hb, hab, he⟩
  have htime := congrArg Prod.fst he
  change a * y.1 + b * w.1 = t at htime
  have hcoord (j : I) : a * y.2 j + b * w.2 j = (corner p L t s).2 j := by
    exact congrArg (fun z : Point I => z.2 j) he
  obtain ⟨i, hi⟩ := hh
  have hyt : y.1 = t := by
    have hyi := interval_bounds hy i
    have hwi := interval_bounds hw i
    have heq := hcoord i
    cases hs : s i
    · have ht' : t = L - p i := by simpa [hingeTime, hs] using hi
      have hc : (corner p L t s).2 i = 0 := by
        simp [corner, hs, lower, ht']
      rw [hc] at heq
      have hy0 := weighted_ge_eq ha hb hab hyi.1 hwi.1 heq
      have hw0 := weighted_ge_eq hb ha (by linarith) hwi.1 hyi.1
        (show b * w.2 i + a * y.2 i = 0 by linarith)
      exact weighted_le_eq ha hb hab (by linarith) (by linarith) htime
    · have ht' : t = p i := by simpa [hingeTime, hs] using hi
      have hc : (corner p L t s).2 i = p i := by simp [corner, hs, upper, ht']
      rw [hc] at heq
      have hyp := weighted_le_eq ha hb hab hyi.2.2.2 hwi.2.2.2 heq
      have hwp := weighted_le_eq hb ha (by linarith) hwi.2.2.2 hyi.2.2.2
        (show b * w.2 i + a * y.2 i = p i by linarith)
      exact weighted_ge_eq ha hb hab (by linarith) (by linarith) htime
  have hwt : w.1 = t := by
    have hc : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    rw [hyt] at htime
    nlinarith
  apply Prod.ext hyt
  funext j
  have hyj := hy.2.2 j
  have hwj := hw.2.2 j
  rw [hyt] at hyj
  rw [hwt] at hwj
  have heq := hcoord j
  cases hs : s j
  · simp only [corner, hs, Bool.false_eq_true, ↓reduceIte] at heq ⊢
    exact weighted_ge_eq ha hb hab hyj.1 hwj.1 heq
  · simp only [corner, hs, ↓reduceIte] at heq ⊢
    exact weighted_le_eq ha hb hab hyj.2 hwj.2 heq

end TwoSiteVertices
