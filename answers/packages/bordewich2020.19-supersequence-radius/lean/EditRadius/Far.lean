module

public import EditRadius.Breaks
public import EditRadius.Erase
public import EditRadius.EligibleCount

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem remove_remote {W : Word} {A : Finset ℕ} {r : ℕ} {s : List Event} {e : Event}
    (he : e ∈ s) (hs : legal W.length A 0 s) (opt : s.length = lev W (write 0 W s))
    (size : s.length ≤ r) :
    ∃ Y g, 0 < g ∧ lev (write 0 W s) Y ≤ g ∧
      ∀ z, legal W.length A 0 z → z.length ≤ 2*r →
        lev (write 0 W s) (write 0 W z) ≤ r →
        tile W r e ∉ bySegment W r z →
        lev Y (write 0 W z) + g ≤ lev (write 0 W s) (write 0 W z) := by
  have order : s.Pairwise (fun a b => tile W r a ≤ tile W r b) :=
    (legal_iff.mp hs).2.imp (fun h => seg_mono W r ((Nat.le_add_right _ _).trans h))
  obtain ⟨a, b, l, m, u, rfl, inside, run, left, right⟩ := find_block (2*G r) order he
  obtain ⟨ha, _, mid, span⟩ := run.ends
  refine ⟨write 0 W (l++u), m.length, List.length_pos_of_mem inside, ?_, ?_⟩
  · have sub : (l++u).Sublist (l++m++u) := (List.sublist_append_left l m).append_right _
    have cost := sub_cost sub hs
    simp only [List.length_append] at cost
    rw [lev_symm]
    omega
  · intro z hz sz d absent
    refine erase_span hs hz sz (mid a ha).2 (seg_le ..) ?_ mid ?_ ?_ opt size d
    · intro f hf
      change tile W r f + G r < tile W r a
      have := left f hf
      omega
    · intro f hf
      change tile W r b + G r < tile W r f
      have := right f hf
      omega
    · intro f hf
      change tile W r f + G r < tile W r a ∨ tile W r b + G r < tile W r f
      by_contra! near
      have len : m.length ≤ r := by
        simp only [List.length_append] at size
        omega
      rw [← Nat.mul_assoc, show 2 * 2 = 4 from rfl] at span
      have bound := span.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (4*G r) len) _)
      have pos := mid e inside
      apply absent
      apply segment_mem hf <;> unfold segmentReach <;> omega

end EditRadius
