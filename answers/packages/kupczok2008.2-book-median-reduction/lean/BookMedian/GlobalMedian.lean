import BookMedian.GlobalCompact

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]
variable {bad : E → E → Prop} {data : I → Vec E} {M : Vec E} {L : ℕ}
variable {weight : I → ℝ}

theorem program_nonempty (short : ShortGeodesics bad L)
    (hM : ∀ e, 0 ≤ M e) (hd : ∀ i, Admissible bad (data i))
    (hdb : ∀ i, InBox M (data i)) : (ProgramSet bad data M L).Nonempty := by
  obtain ⟨z, s, hs, _, _⟩ := program_complete short hM hd hdb 0 zero_admissible
    (fun e => ⟨le_rfl, hM e⟩) (0 : I → ℝ)
  exact ⟨s, z, hs⟩

theorem program_minimum_to_median [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s)
    (hmin : ∀ z' s', Feasible bad data M L z' s' →
      objective weight s ≤ objective weight s') :
    IsGlobalMedian bad data weight (center s) ∧
      objective weight s = medianLoss bad data weight (center s) := by
  have hx := feasible_center_admissible hL hs
  have hxb := feasible_center_inBox hs
  obtain ⟨z₀, s₀, hs₀, _, he₀⟩ := program_complete short hM hd hdb
    (center s) hx hxb weight
  have he : objective weight s = medianLoss bad data weight (center s) := by
    apply le_antisymm
    · exact (hmin z₀ s₀ hs₀).trans_eq he₀
    · exact program_sound hw hs
  refine ⟨⟨hx, ?_⟩, he⟩
  intro y hy
  obtain ⟨z', s', hs', _, he'⟩ := program_complete short hM hd hdb
    (clip M y) (clip_admissible hM hy) (clip_inBox hM hy.1) weight
  calc
    medianLoss bad data weight (center s) = objective weight s := he.symm
    _ ≤ objective weight s' := hmin z' s' hs'
    _ = medianLoss bad data weight (clip M y) := he'
    _ ≤ medianLoss bad data weight y := clip_loss hM hy hd hdb hw

/-- Global attainment and correctness for every admissible sample: the proof
constructs a nonempty compact conic model and then obtains its minimum. -/
theorem global_median_exists [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z s, Feasible bad data M L z s ∧
      (∀ z' s', Feasible bad data M L z' s' → objective weight s ≤ objective weight s') ∧
      IsGlobalMedian bad data weight (center s) ∧
      objective weight s = medianLoss bad data weight (center s) := by
  obtain ⟨z, s, hs, hmin⟩ := exists_program_minimum weight (program_nonempty short hM hd hdb)
  obtain ⟨hmed, heq⟩ := program_minimum_to_median hL short hM hd hdb hw hs hmin
  exact ⟨z, s, hs, hmin, hmed, heq⟩

theorem exact_threshold_iff [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) (q : ℝ) :
    (∃ x, Admissible bad x ∧ medianLoss bad data weight x ≤ q) ↔
      ∃ z s, Feasible bad data M L z s ∧ objective weight s ≤ q := by
  constructor
  · rintro ⟨x, hx, hq⟩
    obtain ⟨z, s, hs, _, he⟩ := program_complete short hM hd hdb
      (clip M x) (clip_admissible hM hx) (clip_inBox hM hx.1) weight
    exact ⟨z, s, hs, he.le.trans ((clip_loss hM hx hd hdb hw).trans hq)⟩
  · rintro ⟨z, s, hs, hq⟩
    exact ⟨center s, feasible_center_admissible hL hs, (program_sound hw hs).trans hq⟩

theorem exact_strict_threshold_iff [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) (q : ℝ) :
    (∃ x, Admissible bad x ∧ medianLoss bad data weight x < q) ↔
      ∃ z s, Feasible bad data M L z s ∧ objective weight s < q := by
  constructor
  · rintro ⟨x, hx, hq⟩
    obtain ⟨z, s, hs, _, he⟩ := program_complete short hM hd hdb
      (clip M x) (clip_admissible hM hx) (clip_inBox hM hx.1) weight
    exact ⟨z, s, hs, he.le.trans_lt ((clip_loss hM hx hd hdb hw).trans_lt hq)⟩
  · rintro ⟨z, s, hs, hq⟩
    exact ⟨center s, feasible_center_admissible hL hs, (program_sound hw hs).trans_lt hq⟩

/-- A feasible upper witness and a strict-threshold infeasibility certificate
bound the true global optimum.  Equality gives a global median certificate. -/
theorem exact_gap_certificate [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s) (q : ℝ)
    (hno : ¬ ∃ z' s', Feasible bad data M L z' s' ∧ objective weight s' < q) :
    (∀ x, Admissible bad x → q ≤ medianLoss bad data weight x) ∧
      medianLoss bad data weight (center s) ≤ objective weight s := by
  refine ⟨?_, program_sound hw hs⟩
  intro x hx
  by_contra h
  have hxq : medianLoss bad data weight x < q := lt_of_not_ge h
  exact hno ((exact_strict_threshold_iff hL short hM hd hdb hw q).1 ⟨x, hx, hxq⟩)

theorem exact_optimum_certificate [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s)
    (hno : ¬ ∃ z' s', Feasible bad data M L z' s' ∧
      objective weight s' < objective weight s) :
    IsGlobalMedian bad data weight (center s) ∧
      medianLoss bad data weight (center s) = objective weight s := by
  obtain ⟨hl, hu⟩ := exact_gap_certificate hL short hM hd hdb hw hs (objective weight s) hno
  have hx := feasible_center_admissible hL hs
  exact ⟨⟨hx, fun y hy => hu.trans (hl y hy)⟩, le_antisymm hu (hl (center s) hx)⟩

theorem zero_weights_origin (hzero : ∀ i, weight i = 0) :
    IsGlobalMedian bad data weight (0 : Vec E) := by
  refine ⟨zero_admissible, ?_⟩
  intro y _
  simp [medianLoss, hzero]

end BookMedian.Global
end
