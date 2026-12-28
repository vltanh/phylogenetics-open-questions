module

public import SwitchingPruning.Table
public import SwitchingPruning.Allowed

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem reachable_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (permit : V → V → Bool) (v : V) :
    reachable i permit v = true ↔ Walk (fun a b => N.arc a b ∧ permit a b = true) N.root v := by
  classical
  obtain ⟨hroot, _, _, hp, hmem, _, ho⟩ := hi
  let D := fun a b => N.arc a b ∧ permit a b = true
  let f := fun u => decide (Walk D N.root u)
  let step := fun (u : V) (prev : V → Bool) =>
    decide (u = i.root) || (i.parents u).any (fun a => permit a u && prev a)
  have hstep : ∀ u prev, (∀ a, N.arc a u → prev a = f a) → step u prev = f u := by
    intro u prev h
    apply Bool.eq_iff_iff.mpr
    simp only [step, f, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, hp,
      Bool.and_eq_true, hroot]
    constructor
    · rintro (rfl | ⟨a, e, hd, ha⟩)
      · exact .nil _
      rw [h a e] at ha
      have hw : Walk D N.root a := of_decide_eq_true ha
      exact hw.trans (.cons ⟨e, hd⟩ (.nil _))
    intro hw
    by_cases hru : u = N.root
    · exact Or.inl hru
    obtain ⟨a, ha, e⟩ := hw.last (Ne.symm hru)
    exact Or.inr ⟨a, e.1, e.2, by rw [h a e.1]; simp [f, ha]⟩
  have h := sweep_spec _ false step f hstep ho v (List.mem_reverse.mpr (hmem v))
  change sweep false step i.order.reverse v = true ↔ Walk D N.root v
  rw [h]
  exact decide_eq_true_eq.to_iff

theorem single_child_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) :
    singleChild i u v = flag N L u v := by
  classical
  have h : i.taxa.all (reachable i fun a b => decide (a = u → b = v)) = true ↔
      Reaches N L (Keep N u v) := by
    simp only [List.all_eq_true, hi.2.1, reachable_correct hi, decide_eq_true_eq, Reaches]
    rfl
  simp only [singleChild, h]
  by_cases hr : Reaches N L (Keep N u v)
  · simp [flag, bit, hr]
  simp [flag, bit, hr]

theorem charges_correct {V : Type*} [DecidableEq V] {N : RankedNetwork V} {L : Set V}
    {i : Input V} (hi : i.fits N L) (u v : V) (h : N.arc u v) :
    charges i u v = flag N L u v := by
  have ha := hi.2.2.1
  have hm := hi.2.2.2.2.1
  unfold charges
  rw [cache_spec _ _ i.order u (hm u), cache_spec _ _ (i.children u) v ((ha u v).mpr h)]
  exact single_child_correct hi u v

end

end SwitchingPruning
