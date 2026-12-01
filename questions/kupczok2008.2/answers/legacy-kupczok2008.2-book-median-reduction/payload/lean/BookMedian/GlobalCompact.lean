import BookMedian.GlobalModel

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]
variable {bad : E → E → Prop} {data : I → Vec E} {M : Vec E} {L : ℕ}

theorem continuous_eNorm : Continuous (eNorm : Vec E → ℝ) := by
  unfold eNorm
  fun_prop

theorem continuous_objective (weight : I → ℝ) :
    Continuous (objective (E := E) (L := L) weight) := by
  unfold objective tau
  fun_prop

theorem feasible_isClosed (z : Masks E I L) :
    IsClosed {s | Feasible bad data M L z s} := by
  classical
  have hb : IsClosed {s : State E I L | ∀ v,
      0 ≤ s v ∧ s v ≤ variableCap M L v} := by
    simp only [Set.setOf_forall, Set.setOf_and]
    apply isClosed_iInter
    intro v
    exact (isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_le (continuous_apply v) continuous_const)
  have hm : IsClosed {s : State E I L | ∀ i t e f,
      bad e f → z i t e = false ∨ z i t f = false} := by
    by_cases h : ∀ i t e f, bad e f → z i t e = false ∨ z i t f = false
    · have heq : {s : State E I L | ∀ i t e f, bad e f → z i t e = false ∨ z i t f = false} = Set.univ := by
        ext s
        exact iff_true_intro h
      rw [heq]
      exact isClosed_univ
    · simpa only [h, Set.setOf_false] using
        (isClosed_empty : IsClosed (∅ : Set (State E I L)))
  have h0 : IsClosed {s : State E I L | ∀ i, node s i 0 = center s} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by unfold node; fun_prop) (by unfold center; fun_prop)
  have h1 : IsClosed {s : State E I L | ∀ i, node s i (Fin.last L) = data i} := by
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by unfold node; fun_prop) continuous_const
  have hl : IsClosed {s : State E I L | ∀ i t e,
      node s i t.castSucc e ≤ maskCap M (z i t) e} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun e => ?_
    exact isClosed_le (by unfold node; fun_prop) continuous_const
  have hr : IsClosed {s : State E I L | ∀ i t e,
      node s i t.succ e ≤ maskCap M (z i t) e} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun e => ?_
    exact isClosed_le (by unfold node; fun_prop) continuous_const
  have hc : IsClosed {s : State E I L | ∀ i t,
      eNorm (node s i t.succ - node s i t.castSucc) ≤ tau s i t} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun t => ?_
    exact isClosed_le (continuous_eNorm.comp (by unfold node; fun_prop))
      (by unfold tau; fun_prop)
  have heq : {s | Feasible bad data M L z s} =
      {s : State E I L | (∀ v, 0 ≤ s v ∧ s v ≤ variableCap M L v) ∧
        (∀ i t e f, bad e f → z i t e = false ∨ z i t f = false) ∧
        (∀ i, node s i 0 = center s) ∧
        (∀ i, node s i (Fin.last L) = data i) ∧
        (∀ i t e, node s i t.castSucc e ≤ maskCap M (z i t) e) ∧
        (∀ i t e, node s i t.succ e ≤ maskCap M (z i t) e) ∧
        (∀ i t, eNorm (node s i t.succ - node s i t.castSucc) ≤ tau s i t)} := by
    ext s
    constructor
    · intro h
      exact ⟨h.bounded, h.masks, h.first, h.last, h.left, h.right, h.soc⟩
    · rintro ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, c, d, e, f, g⟩
  rw [heq]
  simp only [Set.setOf_and]
  exact hb.inter (hm.inter (h0.inter (h1.inter (hl.inter (hr.inter hc)))))

/-- Bounded epigraph coordinates are essential here, even for zero weights. -/
theorem program_isCompact : IsCompact (ProgramSet bad data M L) := by
  classical
  have hz : ∀ z : Masks E I L, IsCompact {s | Feasible bad data M L z s} := by
    intro z
    apply (isCompact_univ_pi (s := fun v : Var E I L =>
      Set.Icc (0 : ℝ) (variableCap M L v)) (fun _ => isCompact_Icc)).of_isClosed_subset
      (feasible_isClosed z)
    intro s hs
    exact fun v _ => hs.bounded v
  convert isCompact_iUnion hz using 1
  ext s
  simp [ProgramSet]

theorem exists_program_minimum (weight : I → ℝ)
    (hne : (ProgramSet bad data M L).Nonempty) :
    ∃ z s, Feasible bad data M L z s ∧
      ∀ z' s', Feasible bad data M L z' s' → objective weight s ≤ objective weight s' := by
  obtain ⟨s, hs, hmin⟩ := program_isCompact.exists_isMinOn hne
    (continuous_objective weight).continuousOn
  obtain ⟨z, hz⟩ := hs
  exact ⟨z, s, hz, fun z' s' hs' => hmin ⟨z', hs'⟩⟩

end BookMedian.Global
end
