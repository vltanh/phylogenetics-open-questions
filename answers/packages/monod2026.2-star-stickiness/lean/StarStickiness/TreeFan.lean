module

public import StarStickiness.Model
public import StarStickiness.Projection

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem Proofs.palm_membership (u : LeafPair X → ℝ) : onFan (palmFan X) u ↔ fourPoint u := by
  constructor
  · rintro ⟨C,hC,hu⟩ a b c d p q r s t v
    rcases (mem_filter.mp hC).2 a b c d p q r s t v with he|he
    · exact le_max_of_le_left (by have h := hu _ he; simp only [gap] at h; linarith)
    · exact le_max_of_le_right (by have h := hu _ he; simp only [gap] at h; linarith)
  intro h
  refine ⟨univ.filter (fun q => 0 ≤ gap q u),mem_filter.mpr ⟨mem_univ _,?_⟩,
    fun q hq => (mem_filter.mp hq).2⟩
  intro a b c d p q r s t v
  rcases le_max_iff.mp (h a b c d p q r s t v) with he|he
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,by simp only [gap]; linarith⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,by simp only [gap]; linarith⟩)

omit [Fintype E] [Nonempty E] in
theorem gap_line (q : Facet E) (z d : E → ℝ) (t : ℝ) :
    gap q (along z d t) = gap q z + t * gap q d := by
  unfold gap along
  ring

omit [Fintype E] [Nonempty E] in
theorem gap_sub (q : Facet E) (z d : E → ℝ) :
    gap q (z-d) = gap q z - gap q d := by
  simp only [gap,Pi.sub_apply]
  ring

omit [Fintype E] [Nonempty E] in
theorem gap_shift (q : Facet E) (u : E → ℝ) (c : ℝ) :
    gap q (fun e => u e - c) = gap q u := by
  simp only [gap]
  ring

omit [Fintype E] [Nonempty E] in
theorem tangent_segment {C : Finset (Facet E)} {z u : E → ℝ}
    (hz : fits C z) (hu : fits C u) : tangent C z (u-z) := by
  refine ⟨hz,fun q hq he => ?_⟩
  rw [gap_sub,he,sub_zero]
  exact hu q hq

omit [Fintype E] [Nonempty E] in
theorem eventually_fits {C : Finset (Facet E)} {z d : E → ℝ}
    (hd : tangent C z d) : ∀ᶠ t in 𝓝[>] (0:ℝ), fits C (along z d t) := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : C, 0 ≤ gap q.val (along z d t) := by
    refine eventually_all.mpr fun q => ?_
    simp only [gap_line]
    rcases (hd.1 q q.property).eq_or_lt with he|hg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg he.le (mul_nonneg (le_of_lt ht) (hd.2 q q.property he.symm))
    have hh : Continuous (fun t => gap q.val z + t * gap q.val d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hl : Tendsto (fun t => gap q.val z + t * gap q.val d) (𝓝[>] (0 : ℝ)) (𝓝 (gap q.val z)) :=
      by simpa using hh.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
    exact (hl.eventually_const_lt hg).mono fun _ he => he.le
  exact h.mono fun _ he q hq => he ⟨q,hq⟩

omit [Nonempty E] in
theorem elementary_finite : {d : E → ℝ | elementary d}.Finite := by
  let tags (d : E → ℝ) := univ.filter fun q => 0 ≤ gap q d
  refine Set.Finite.of_injOn (f := tags) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro d hd u hu he
  refine (hd.2 u hu.1 ?_).symm
  intro q hq
  have h : q ∈ tags d := mem_filter.mpr ⟨mem_univ _,hq⟩
  rw [he] at h
  exact (mem_filter.mp h).2

omit [Nonempty E] in
theorem Proofs.tests_finite (G : Fan E) (z : E → ℝ) : (tests G z).Finite :=
  elementary_finite.subset fun _ h => h.1

omit [Fintype E] [Nonempty E] in
theorem coarser.tangent {C : Finset (Facet E)} {z d u : E → ℝ}
    (h : coarser d u) (hd : tangent C z d) : tangent C z u :=
  ⟨hd.1,fun q hq he => h q (hd.2 q hq he)⟩

omit [Fintype E] [Nonempty E] in
theorem coarser.order {d u : E → ℝ} (h : coarser d u) {e f : E} (hef : d e ≤ d f) :
    u e ≤ u f := by
  have hv := h (f,e,e,e) (by simp only [gap];linarith)
  simp only [gap] at hv
  linarith

omit [Fintype E] [Nonempty E] in
theorem coarser.trans {d u v : E → ℝ} (h : coarser d u) (h' : coarser u v) : coarser d v :=
  fun q he => h' q (h q he)

theorem unit_extrema {d : E → ℝ} (h : unit d) :
    ∃ a b, d a = 0 ∧ d b = 1 ∧ ∀ e, d a ≤ d e ∧ d e ≤ d b := by
  obtain ⟨a,ha⟩ := min_ne d
  obtain ⟨b,hb⟩ := max_ne d
  exact ⟨a,b,(mem_min.mp ha).trans h.1,(mem_max.mp hb).trans h.2,fun e =>
    ⟨(mem_min.mp ha).le.trans (lo_le d e),(le_hi d e).trans (mem_max.mp hb).ge⟩⟩

omit [Fintype E] [Nonempty E] in
theorem unit_radius {d : E → ℝ} (h : unit d) : Radius d = 1 := by
  rw [radius_eq,h.1,h.2,sub_zero]

def normalizeDir (d : E → ℝ) : E → ℝ := fun e => (d e - lo d) / Radius d

theorem normalize_unit {d : E → ℝ} (hr : 0 < Radius d) : unit (normalizeDir d) := by
  obtain ⟨a,ha⟩ := min_ne d
  obtain ⟨b,hb⟩ := max_ne d
  have hl (e : E) : normalizeDir d a ≤ normalizeDir d e :=
    div_le_div_of_nonneg_right (sub_le_sub ((mem_min.mp ha).le.trans (lo_le d e)) le_rfl) hr.le
  have hh (e : E) : normalizeDir d e ≤ normalizeDir d b :=
    div_le_div_of_nonneg_right (sub_le_sub ((le_hi d e).trans (mem_max.mp hb).ge) le_rfl) hr.le
  refine ⟨(lo_eq hl).trans ?_,(hi_eq hh).trans ?_⟩
  · simp [normalizeDir,mem_min.mp ha]
  · unfold normalizeDir
    rw [mem_max.mp hb,← radius_eq,div_self hr.ne']

omit [Nonempty E] [Fintype E] in
theorem normalize_coarser {d : E → ℝ} (hr : 0 < Radius d) : coarser d (normalizeDir d) := by
  intro q hq
  have he : gap q (normalizeDir d) = gap q d / Radius d := by
    unfold gap normalizeDir
    ring
  rw [he]
  exact div_nonneg hq hr.le

end StarStickinessDraft
