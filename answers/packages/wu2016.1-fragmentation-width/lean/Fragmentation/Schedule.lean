module

public import Fragmentation.Advance

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem box_cons {A : Axis} {L : Axes} {a : ℕ} {r : Counts} :
    a :: r ∈ box (A :: L) ↔ 0 < a ∧ a ≤ A.cap ∧ r ∈ box L := by
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
  constructor
  · rintro ⟨k, hk, s, hs, he, rfl⟩
    exact ⟨by omega, by omega, hs⟩
  · rintro ⟨ha, hc, hr⟩
    exact ⟨a-1, by omega, r, hr, by omega, rfl⟩

theorem box_pos (L : Axes) (r : Counts) (hr : r ∈ box L) : ∀ a ∈ r, 0 < a := by
  induction L generalizing r with
  | nil =>
      simp [box] at hr
      simp [hr]
  | cons A L ih =>
      cases r with
      | nil => simp
      | cons b r =>
          obtain ⟨hb, _, h⟩ := box_cons.mp hr
          intro a ha
          rcases List.mem_cons.mp ha with rfl | h'
          · exact hb
          · exact ih r h _ h'

theorem tensor_support (L : Axes) (f g : Counts → ℝ) (h : ∀ r ∈ box L, f r = g r) :
    tensor L f = tensor L g := by
  induction L generalizing f g with
  | nil => exact h [] (by simp [box])
  | cons A L ih =>
      rw [tensor, tensor]
      apply Axis.congr
      intro a ha hc
      apply ih
      intro r hr
      exact h _ (box_cons.mpr ⟨ha,hc,hr⟩)

theorem mem_keys (M : Mixture) (r : Counts) : r ∈ keys M ↔ ∃ z ∈ M, r ∈ box z.2 := by
  simp [keys]

/-- `prop:mixture` A cut replaces a mixture by point masses on its boxes. -/
theorem mass_pack (M : Mixture) (f : Counts → ℝ) : mass (pack M) f = mass M f := by
  let s := (M.flatMap (fun z => box z.2)).toFinset
  calc
    _ = sumR (keys M) (fun r => mass M (fun u => if u = r then 1 else 0) * f r) := by
      rw [mass, pack, sumR_map]
      apply sumR_congr
      intro r hr
      obtain ⟨z, _, hz⟩ := (mem_keys M r).mp hr
      rw [tensor_dirac r (box_pos z.2 r hz)]
    _ = ∑ r ∈ s, mass M (fun u => if u = r then 1 else 0) * f r := sumR_toList _ _
    _ = mass M f := by
      simp only [mass, ← sumR_mul_right, ← sumR_sum]
      apply sumR_congr
      intro z hz
      simp only [mul_assoc, ← mul_sum]
      congr 1
      simp only [mul_comm (tensor z.2 _), ← tensor_scale, ← tensor_total]
      apply tensor_support
      intro r hr
      have h : r ∈ s := mem_toList.mp ((mem_keys M r).mpr ⟨z,hz,hr⟩)
      simp [mul_ite, h]

/-- `thm:schedule` Arbitrary cuts preserve every count test. -/
theorem schedule_exact (P : Schedule) (f : Counts → ℝ) :
    mass P.rows f = compressedEval P.program f := by
  induction P generalizing f with
  | seed F =>
      have hp : ∀ a ∈ counts F, 0 < a := by
        intro a ha
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        exact t.size_pos
      simp only [Schedule.rows, Schedule.program, mass, sumR_cons, sumR_nil, add_zero,
        tensor_dirac _ hp, compressedEval]
  | branch n c P ih =>
      rw [Schedule.rows, Schedule.program, mass_advance, ih, compressedEval]
  | join plan P Q ihP ihQ =>
      simp only [Schedule.rows, Schedule.program, mass_combine, ihP, ihQ, compressedEval]
  | cut P ih => rw [Schedule.rows, Schedule.program, mass_pack, ih]

/-- `thm:schedule` The scheduled root test equals the fine likelihood. -/
theorem schedule_likelihood (P : Schedule) :
    fineEval P.program completed = mass P.rows completedCounts := by
  rw [likelihood_exact, schedule_exact]

end Fragmentation
