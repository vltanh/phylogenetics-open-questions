module

public import BandGibbs.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BandGibbsChallenge

open Classical

section

variable {V : Type} [Fintype V] {m : ℕ} (G : PrefixGraph V m) (B : Band V m)

private theorem accepted_nonneg (hG : BoundedRows G) (p : Path V m) :
    0 ≤ acceptedWeight G p := by
  unfold acceptedWeight productWeight
  split_ifs
  · exact Finset.prod_nonneg (fun _ _ => hG.1 _ _ _)
  · exact le_rfl

private theorem outside_mass :
    total G - insideMass G B = ∑ p : Path V m, if Inside B p then 0 else acceptedWeight G p := by
  unfold total insideMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

end

theorem exact_draw_mass {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (hG : BoundedRows G) (_hstart : B 0 G.start)
    (hZ : 0 < total G) (p : Path V m) :
    algorithmPathMass G B p = acceptedWeight G p / total G := by
  unfold algorithmPathMass
  change (if Inside B p then _ else _) = _
  have wnon := accepted_nonneg G hG
  by_cases hin : Inside B p
  · rw [if_pos hin]
    by_cases hz : insideMass G B = 0
    · have hw : acceptedWeight G p ≤ insideMass G B := by
        simpa only [insideMass, hin, ite_true] using
          Finset.single_le_sum (f := fun q : Path V m => if Inside B q then acceptedWeight G q else 0)
            (fun q _ => by split_ifs <;> simp [wnon q]) (Finset.mem_univ p)
      have hwz : acceptedWeight G p = 0 := by linarith [wnon p]
      simp [hwz]
    · field_simp [hz, hZ.ne'] <;> ring
  · rw [if_neg hin]
    by_cases hz : total G - insideMass G B = 0
    · have hw : acceptedWeight G p ≤ total G - insideMass G B := by
        rw [outside_mass]
        simpa only [hin, ite_false] using
          Finset.single_le_sum (f := fun q : Path V m => if Inside B q then 0 else acceptedWeight G q)
            (fun q _ => by split_ifs <;> simp [wnon q]) (Finset.mem_univ p)
      have hwz : acceptedWeight G p = 0 := by linarith [wnon p]
      simp [hwz]
    · field_simp [hz, hZ.ne'] <;> ring

end BandGibbsChallenge
