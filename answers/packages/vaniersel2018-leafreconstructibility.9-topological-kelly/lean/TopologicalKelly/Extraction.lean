import TopologicalKelly.Defs

/-!
Primitive extraction of a leaf-deletion representative. A unique incident edge
is derived from degree one, not supplied as an occurrence-transport premise.
We retain any degree-two vertex created by deletion; Subdivision proves that
suppressing it preserves the supported-pattern count.
-/
namespace TopologicalKelly
open scoped BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

private abbrev incident (host : E → ℕ × ℕ) (e : E) (x : ℕ) : Prop :=
  (host e).1=x ∨ (host e).2=x

private theorem degree_full_eq_incident_card (host : E → ℕ × ℕ)
    (hloop : ∀e,(host e).1≠(host e).2) (x : ℕ) :
    degree host (fun _ => true) x =
      (Finset.univ.filter (fun e => incident host e x)).card := by
  classical
  have each : ∀e, bit true*(hit (host e).1 x+hit (host e).2 x) =
      if incident host e x then 1 else 0 := by
    intro e
    by_cases ha : (host e).1=x
    · have hb : (host e).2≠x := by
        intro h; exact hloop e (ha.trans h.symm)
      simp [bit,hit,incident,ha,hb]
    · by_cases hb : (host e).2=x
      · simp [bit,hit,incident,ha,hb]
      · simp [bit,hit,incident,ha,hb]
  simp only [degree,each]
  simp

/-- Degree-one terminal incidence determines a unique leaf edge. -/
theorem unique_leaf_edge (host : E → ℕ × ℕ)
    (hloop : ∀e,(host e).1≠(host e).2) (x : ℕ)
    (hx : degree host (fun _ => true) x=1) :
    ∃ e0 : E, ((host e0).1=x ∨ (host e0).2=x) ∧
      ∀ e : E, (host e).1=x ∨ (host e).2=x → e=e0 := by
  classical
  have hc : (Finset.univ.filter (fun e => incident host e x)).card=1 := by
    rw [← degree_full_eq_incident_card host hloop x]
    exact hx
  obtain ⟨e0,he0⟩ := Finset.card_eq_one.mp hc
  have hi : incident host e0 x := by
    have : e0∈Finset.univ.filter (fun e => incident host e x) := by rw [he0]; simp
    simpa using this
  refine ⟨e0,hi,?_⟩
  intro e he
  have hm : e ∈ Finset.univ.filter (fun e => incident host e x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  rw [he0] at hm
  simpa using hm

/-- Every loop-free indexed graph with a degree-one distinguished vertex has a
geometric deletion chart, with no occurrence or counting assumption. -/
theorem leaf_chart_exists (X : Finset ℕ) (host : E → ℕ × ℕ)
    (hloop : ∀e,(host e).1≠(host e).2) (x : ℕ) (hxX : x∈X)
    (hx : degree host (fun _ => true) x=1) :
    Nonempty (DeletionChart X host x) := by
  classical
  obtain ⟨e0,he0,hunique⟩ := unique_leaf_edge host hloop x hx
  obtain ⟨p,hpx,hends⟩ : ∃p : ℕ, p≠x ∧ SameEdge (host e0) (p,x) := by
    rcases he0 with ha | hb
    · refine ⟨(host e0).2,?_,Or.inr ?_⟩
      · intro h; exact hloop e0 (ha.trans h.symm)
      · exact Prod.ext ha rfl
    · refine ⟨(host e0).1,?_,Or.inl ?_⟩
      · intro h; exact hloop e0 (h.trans hb.symm)
      · exact Prod.ext rfl hb
  have fresh : ∀e : E, e≠e0 → (host e).1≠x ∧ (host e).2≠x := by
    intro e he
    constructor
    · intro h; exact he (hunique e (Or.inl h))
    · intro h; exact he (hunique e (Or.inr h))
  let Rest := {e : E // e≠e0}
  let m : ℕ := Fintype.card Rest
  let enum : Rest ≃ Fin m := Fintype.equivFin Rest
  let singleton : {e : E // ¬e≠e0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨e0,by simp⟩
      left_inv := by
        intro e
        apply Subtype.ext
        exact (not_ne_iff.mp e.property).symm
      right_inv := by intro u; cases u; rfl }
  let index : E ≃ Fin m ⊕ Unit :=
    (Equiv.sumCompl (fun e : E => e≠e0)).symm.trans (Equiv.sumCongr enum singleton)
  let base : Fin m → ℕ × ℕ := fun i => host (enum.symm i).val
  have g : PlainGeometry X base p x :=
    { leaf_mem := hxX
      p_ne_x := hpx
      fresh_x := fun i => fresh (enum.symm i).val (enum.symm i).property }
  have hlocal : ∀e, SameEdge (host e) (plainEnds base p x (index e)) := by
    intro e
    by_cases he : e=e0
    · subst e
      have hi : index e0=Sum.inr () := by
        simp [index,singleton,Equiv.sumCompl_symm_apply_of_neg (by simp : ¬e0≠e0)]
      simpa [hi,plainEnds] using hends
    · have hi : index e=Sum.inl (enum ⟨e,he⟩) := by
        apply index.symm.injective
        simp [index]
      rw [hi]
      change SameEdge (host e) (base (enum ⟨e,he⟩))
      simp only [base,Equiv.symm_apply_apply]
      exact Or.inl rfl
  exact ⟨DeletionChart.plain m index base p g hlocal⟩

/-- Simultaneous charts for all distinguished degree-one vertices. These are
ordinary edge-deletion representatives before optional degree-two suppression. -/
theorem leaf_charts_exist (X : Finset ℕ) (host : E → ℕ × ℕ)
    (hloop : ∀e,(host e).1≠(host e).2)
    (hleaf : ∀x∈X, degree host (fun _ => true) x=1) :
    Nonempty ((x : X) → DeletionChart X host x.1) := by
  classical
  exact ⟨fun x => Classical.choice (leaf_chart_exists X host hloop x.1 x.2 (hleaf x.1 x.2))⟩

end TopologicalKelly
