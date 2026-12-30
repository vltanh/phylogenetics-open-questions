module

public import Bicomb.AllocationPoint

@[expose] public noncomputable section

namespace Bicomb.Allocation

open scoped Classical

variable {p : Law} {x c : Labels}

theorem sum_error (p : Law) (x c : Labels) (q : Hierarchy → Prop) :
    (∑ t ∈ (x \ c).powerset.powerset, if q t then pointError p x c t else 0) =
      mass p x (fun h => c ∈ h ∧ q (restrictTree h (x \ c))) -
      mass p x (fun h => c ∈ h) * mass p (x \ c) q := by
  have he := joint_average p x (x \ c) (fun t => if q t then 1 else 0) (fun h => c ∈ h)
  have hh : mass p x (fun h => c ∈ h ∧ q (restrictTree h (x \ c))) =
      expect p x (fun h => @ite ℝ (c ∈ h) (Classical.propDecidable _)
        (if q (restrictTree h (x \ c)) then 1 else 0) 0) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases h₁ : c ∈ h <;> by_cases h₂ : q (restrictTree h (x \ c)) <;> simp [h₁, h₂]
  have hm : mass p (x \ c) q =
      ∑ t ∈ (x \ c).powerset.powerset, if q t then p (x \ c) t else 0 := rfl
  rw [hh, he, hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : q t <;> simp [h, pointError]

theorem sum_points (hp : ProbabilityLaw p) (hc : c ⊂ x) :
    (∑ t ∈ (x \ c).powerset.powerset, pointError p x c t) = 0 := by
  simpa [(hp _ (Finset.sdiff_nonempty.mpr hc.2)).2.2] using sum_error p x c (fun _ => True)

theorem sum_orbit (hp : ProbabilityLaw p) (hc : c ⊂ x)
    (hz : rootError p x c = 0) (t : Hierarchy) :
    (∑ u ∈ (x \ c).powerset.powerset,
      if branching (x \ c) u ↔ branching (x \ c) t then pointError p x c u else 0) = 0 := by
  have e := (sum_error p x c (branching (x \ c))).trans hz
  by_cases ht : branching (x \ c) t
  · simpa only [ht, iff_true] using e
  · have he := congrArg₂ (· - ·) (sum_points hp hc) e
    rw [← Finset.sum_sub_distrib, sub_zero] at he
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : branching (x \ c) u <;> simp [ht, hu]

private theorem point_zero_of_sum {α : Type} {s : Finset α} {t : α} (ht : t ∈ s)
    (f : α → ℝ) (hs : ∑ u ∈ s, f u = 0) (he : ∀ u, f u = 0 ∨ f u = f t) : f t = 0 := by
  rcases le_total 0 (f t) with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ =>
      (he u).elim (fun e => e.ge) (fun e => h.trans_eq e.symm))).mp hs t ht
  · exact (Finset.sum_eq_zero_iff_of_nonpos (fun u _ =>
      (he u).elim (fun e => e.le) (fun e => e.trans_le h))).mp hs t ht

/-- On at most four survivors, the scalar root equation implies the labelled law. -/
theorem eliminate_of_root (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hb : BicombSupport p) (hc : c ⊂ x)
    (hn : (x \ c).card ≤ 4) (hpos : 0 < mass p x (fun h => c ∈ h))
    (hz : rootError p x c = 0) : Eliminate p x c := by
  refine ⟨hpos, fun t => sub_eq_zero.mp ?_⟩
  change pointError p x c t = 0
  by_cases ht : p (x \ c) t = 0
  · exact zero_of_null hp hs hc ht
  have hne := Finset.sdiff_nonempty.mpr hc.2
  obtain ⟨_, _, ht'⟩ := (history_iff_represents _ _).mp (hb _ hne t ht)
  have hsum := sum_orbit hp hc hz t
  have e := point_zero_of_sum ht'.subset _ hsum (by
    intro u
    by_cases hu : branching (x \ c) u ↔ branching (x \ c) t
    · simpa only [ite_eq_left hu, iff_self, ite_true] using point_orbit hp he hs hb hc hn ht hu
    · left
      rw [ite_eq_right hu])
  simpa using e

end Bicomb.Allocation
