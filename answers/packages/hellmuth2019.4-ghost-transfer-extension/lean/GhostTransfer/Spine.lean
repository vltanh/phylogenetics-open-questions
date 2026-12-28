module

public import GhostTransfer.Trace
public import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V]
variable (I : Input V S)

def treetop (v : V) := Classical.choose (component_root I v)

theorem treetop_spec (v : V) : Top I (treetop I v) ∧ VReach I (treetop I v) v :=
  Classical.choose_spec (component_root I v)

theorem treetop_root {v : V} (h : Top I v) : treetop I v = v :=
  top_unique I (treetop_spec I v).1 h (treetop_spec I v).2 .refl

theorem treetop_path {u v : V} (p : VReach I u v) : treetop I u = treetop I v :=
  top_unique I (treetop_spec I u).1 (treetop_spec I v).1
    ((treetop_spec I u).2.trans p) (treetop_spec I v).2

theorem Sketch.fixed_path {I : Input V S} (A : Sketch I) {u v : V}
    (p : VReach I u v) : A.level u = A.level v := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (A.fixed _ _ e)

variable [Fintype S] [DecidableEq S]

/-- `lem:spine` The component roots can be assigned to gates with distinct attachment arcs. -/
theorem sketch_exists (hs : 2 ≤ Fintype.card S) : Nonempty (Sketch I) := by
  obtain ⟨B⟩ := core_exists I
  by_cases ha : active I
  · obtain ⟨a,b,ta,tb,diff⟩ := B.top_split ha hs
    let R := univ.filter fun u => Top I u ∧ u ≠ a ∧ u ≠ b
    let n := R.card
    let e : R ≃ Fin n := R.equivFin
    let tier (u : V) : Fin (n+1) := if h : u ∈ R then (e ⟨u,h⟩).succ else 0
    have zero : ∀ v, v = a ∨ v = b → tier v = 0 := by
      rintro _ (rfl|rfl) <;> simp [tier,R]
    refine ⟨⟨B,n,fun v => tier (treetop I v),?_,?_,?_,?_⟩⟩
    · exact fun _ _ h => congrArg tier (treetop_path I (.single h))
    · intro _
      refine ⟨a,b,ta,tb,?_,?_,diff⟩
      · rw [treetop_root I ta]
        exact zero _ (.inl rfl)
      · rw [treetop_root I tb]
        exact zero _ (.inr rfl)
    · intro _ i hi
      let j : Fin n := ⟨i.val - 1,by omega⟩
      let z := e.symm j
      have hz := (mem_filter.mp z.property).2.1
      refine ⟨z.val,hz,?_⟩
      rw [treetop_root I hz]
      unfold tier
      rw [dite_eq_left z.property]
      change (e (e.symm j)).succ = i
      rw [e.apply_symm_apply]
      exact Fin.ext (show i.val - 1 + 1 = i.val by omega)
    · intro v w tv tw he hf
      rw [treetop_root I tv,treetop_root I tw] at he
      have alt : ∀ u, Top I u → u ∉ R → u = a ∨ u = b := by
        intro u tu hu
        by_contra h
        exact hu (mem_filter.mpr ⟨mem_univ _,tu,fun x => h (.inl x),fun x => h (.inr x)⟩)
      unfold tier at he
      split at he <;> split at he
      · exact congrArg Subtype.val (e.injective (Fin.succ_injective _ he))
      · exact (Fin.succ_ne_zero _ he).elim
      · exact (Fin.succ_ne_zero _ he.symm).elim
      · rename_i nv nw
        rcases alt v tv nv with rfl|rfl <;> rcases alt w tw nw with rfl|rfl
        · rfl
        · exact (diff hf).elim
        · exact (diff hf.symm).elim
        · rfl
  · refine ⟨⟨B,0,fun _ => 0,fun _ _ _ => rfl,fun h => (ha h).elim,fun h => (ha h).elim,?_⟩⟩
    intro v w tv tw _ _
    exact (tv.resolve_right (fun x => ha ⟨v,x⟩)).trans
      (tw.resolve_right (fun x => ha ⟨w,x⟩)).symm

end
end GhostTransfer
