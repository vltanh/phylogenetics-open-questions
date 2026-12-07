module

public import PamPosteriorTrees.Quartet

public section

open scoped BigOperators

namespace PamPosteriorTrees

theorem sharp_split_interval {K : Type*} [Fintype K] (val : K → ℝ)
    (p : QState (K → ℝ)) (s : Option (Fin 3))
    (hfeasible : ∃ q, Coherent val p q) :
    ∃ lo hi, Coherent val p lo ∧ Coherent val p hi ∧
      ∀ q, Coherent val p q →
        splitMass val lo s ≤ splitMass val q s ∧ splitMass val q s ≤ splitMass val hi s := by
  classical
  let laws : Set (QState K → ℝ) := {q | Coherent val p q}
  let pos : Set (QState K → ℝ) := ⋂ x, {q | 0 ≤ q x}
  let unit : Set (QState K → ℝ) := {q | ∑ x, q x = 1}
  let marginals : Set (QState K → ℝ) := ⋂ i, ⋂ b, ⋂ a,
    {q | quartetMarginal q i b a = p i b a}
  let support : Set (QState K → ℝ) := ⋂ x : {x : QState K // ¬Additive (fun i b => val (x i b))},
    {q | q x = 0}
  have hlaws : laws = (pos ∩ unit) ∩ marginals ∩ support := by
    ext q
    simp only [laws, pos, unit, marginals, support, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Coherent, Joint, MassLaw]
    constructor
    · rintro ⟨⟨⟨hq, hsum⟩, hm⟩, hh⟩
      refine ⟨⟨⟨hq, hsum⟩, fun i b a => by rw [hm]⟩, fun x => ?_⟩
      exact le_antisymm (le_of_not_gt fun h => x.property (hh x h)) (hq x)
    · rintro ⟨⟨⟨hq, hsum⟩, hm⟩, hh⟩
      refine ⟨⟨⟨hq, hsum⟩, funext fun i => funext fun b => funext fun a => hm i b a⟩, ?_⟩
      intro x hx
      by_contra ha
      have hzero := hh ⟨x, ha⟩
      exact hx.ne' hzero
  have hc : IsClosed laws := by
    rw [hlaws]
    apply IsClosed.inter (IsClosed.inter (IsClosed.inter _ _) _) _
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · apply isClosed_eq _ continuous_const
      fun_prop
    · apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro b
      apply isClosed_iInter
      intro a
      apply isClosed_eq _ continuous_const
      unfold quartetMarginal
      fun_prop
    · exact isClosed_iInter fun x => isClosed_eq (continuous_apply x.val) continuous_const
  have hcomp : IsCompact laws := by
    apply (isCompact_univ_pi (s := fun _ : QState K => Set.Icc (0 : ℝ) 1)
      (fun _ => isCompact_Icc)).of_isClosed_subset hc
    intro q hq x _
    have hnonneg := hq.1.1.1
    have hm : q x ≤ ∑ y, q y :=
      Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)
    exact ⟨hnonneg x, hq.1.1.2 ▸ hm⟩
  have hcont : Continuous fun q : QState K → ℝ => splitMass val q s := by
    unfold splitMass
    fun_prop
  obtain ⟨lo, hlo, hmin⟩ := hcomp.exists_isMinOn hfeasible hcont.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hcomp.exists_isMaxOn hfeasible hcont.continuousOn
  exact ⟨lo, hi, hlo, hhi, fun _ hq => ⟨hmin hq, hmax hq⟩⟩

end PamPosteriorTrees
