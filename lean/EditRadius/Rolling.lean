module

public import EditRadius.Order

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem stage_stays {W : Word} {A : Finset ℕ} {r : ℕ} {z l : List Event} {v : List Duo}
    (s : Stage W A r z l v) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) :
    stays W r z l v := by
  induction v using WellFounded.induction (measure (fun w : List Duo => w.length)).wf
      generalizing l with
  | h v ih =>
    cases v with
    | nil => exact fun _ => le_rfl
    | cons d v =>
      by_cases stay : d.1.pos = d.2.pos
      · obtain ⟨nextStage,back⟩ := stage_fixed s stay
        exact back (ih v (show v.length < (d::v).length by simp) nextStage)
      obtain ⟨m,u,t,a,b,p,h,gs⟩ := split_moving s stay
      have len : u.length < (d::v).length := by
        rw [h, List.length_append]
        have := gs.pos
        omega
      rw [h]
      exact gs.proceed hz sz (fun _ nextStage => ih u len nextStage)

/-- **Proposition 6** (`prop:transfer`). Transfer for surviving events with the same segment indices. -/
theorem fixed_segments_cost {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (fix : fixedSegments W r v)
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    lev (write 0 W (rights v)) (write 0 W z) ≤ lev (write 0 W (lefts v)) (write 0 W z) := by
  obtain ⟨legalPaint, saving⟩ := paint_all ok fix hs ht hz sz size d
  have st : Stage W A r z [] v :=
    ⟨ok,fix,legalPaint,ht,by simp [clears],by simpa using size⟩
  exact (stage_stays st hz sz (saving.trans d)).trans saving

end EditRadius
