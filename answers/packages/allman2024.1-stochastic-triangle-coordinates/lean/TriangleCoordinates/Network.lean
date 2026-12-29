module

public import TriangleCoordinates.Normalization

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem capacity_pos {I E : Type} (w : Wiring I E) (q : I → Core)
    (hq : ∀ i, valid (q i)) (e : E) : 0 < capacity w q e := by
  unfold capacity join
  apply mul_pos (gain_bounds _ (hq _) _).1
  cases w.second e
  · exact one_pos
  · exact (gain_bounds _ (hq _) _).1

theorem project_candidate {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : candidate (project w p) (shifts p) = p.cycle := by
  funext i
  exact (shift_admissible _ (hp.1 i)).2

theorem project_accepts {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : accepts w (project w p) (shifts p) := by
  refine ⟨fun i => (shift_admissible _ (hp.1 i)).1,fun e => ?_⟩
  rw [project_candidate w p hp]
  have h := capacity_pos w p.cycle hp.1 e
  exact ⟨mul_pos (hp.2 e).1 h,mul_lt_of_lt_one_left h (hp.2 e).2⟩

theorem decode_project {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : decode w (project w p) (shifts p) = p := by
  apply Config.ext
  · exact project_candidate w p hp
  · funext e
    unfold decode
    rw [project_candidate w p hp]
    exact mul_div_cancel_right₀ (p.edge e) (capacity_pos w p.cycle hp.1 e).ne'

theorem decode_valid {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : stochasticNetwork (decode w s r) := by
  have h : ∀ i, valid (candidate s r i) := fun i => (lift_admissible _ _ (hr.1 i)).1
  refine ⟨h, fun e => ?_⟩
  have hC := capacity_pos w (candidate s r) h e
  exact ⟨div_pos (hr.2 e).1 hC,(div_lt_one hC).2 (hr.2 e).2⟩

theorem project_decode {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : project w (decode w s r) = s := by
  apply Search.ext
  · funext i
    exact (lift_admissible _ _ (hr.1 i)).2.1
  · funext e
    exact div_mul_cancel₀ _ (capacity_pos w _ (decode_valid w s r hr).1 e).ne'

theorem shifts_decode {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : shifts (decode w s r) = r := by
  funext i
  exact (lift_admissible _ _ (hr.1 i)).2.2

theorem network_image {I E : Type} (w : Wiring I E) (s : Search I E) :
    (∃ p, stochasticNetwork p ∧ project w p = s) ↔ ∃ r, accepts w s r := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨shifts p,project_accepts w p hp⟩
  · rintro ⟨r,hr⟩
    exact ⟨decode w s r,decode_valid w s r hr,project_decode w s r hr⟩

theorem network_fibre {I E : Type} (w : Wiring I E) (s : Search I E) (p : Config I E) :
    (stochasticNetwork p ∧ project w p = s) ↔ ∃! r, accepts w s r ∧ decode w s r = p := by
  constructor
  · rintro ⟨hp,rfl⟩
    refine ⟨shifts p,⟨project_accepts w p hp,decode_project w p hp⟩,?_⟩
    rintro r ⟨hr,he⟩
    exact (shifts_decode w _ _ hr).symm.trans (congrArg shifts he)
  · rintro ⟨r,⟨hr,rfl⟩,_⟩
    exact ⟨decode_valid w s r hr,project_decode w s r hr⟩

theorem network_dimension {I E : Type} [Fintype I] [Fintype E] [Nonempty I]
    (k : ℕ) : k + 3*Fintype.card I + Fintype.card E <
      k + 4*Fintype.card I + Fintype.card E := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  omega

end

end TriangleCoordinates
