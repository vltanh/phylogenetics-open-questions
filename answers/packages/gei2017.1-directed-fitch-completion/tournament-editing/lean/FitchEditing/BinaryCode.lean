module

public import FitchEditing.ModelDefs

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

def pushCode (i : ℕ) (m : Bool) (q : List ℕ) :=
  if m || !q.isEmpty then i :: q else []

theorem push_empty (i : ℕ) (m : Bool) (q : List ℕ) :
    (!(pushCode i m q).isEmpty) = (m || !q.isEmpty) := by
  cases q <;> cases m <;> rfl

theorem push_same (i : ℕ) (m : Bool) (q p : List ℕ) :
    pushCode i m q <+: pushCode i m p ↔ q <+: p := by
  cases q <;> cases p <;> cases m <;> simp [pushCode,List.cons_prefix_cons]

theorem push_other (i j : ℕ) (h : i ≠ j) (m n : Bool) (q p : List ℕ) :
    ¬ pushCode i m q <+: pushCode j n p ↔ (m || !q.isEmpty) = true := by
  cases q <;> cases p <;> cases m <;> cases n <;> simp [pushCode,List.cons_prefix_cons,h]

theorem code_binary {s : Shape} (t : MarkedTree s) :
    ∃ q : s.Leaf → List ℕ, (∀ x y, t.xenology x y = true ↔ ¬q y <+: q x) ∧
      ∀ x, t.active x = !(q x).isEmpty := by
  induction t with
  | tip => exact ⟨fun _ => [],by simp [MarkedTree.xenology],fun _ => rfl⟩
  | fork m n l r il ir =>
    obtain ⟨u,ha,a⟩ := il
    obtain ⟨v,hb,b⟩ := ir
    refine ⟨Sum.elim (fun i => pushCode 0 m (u i)) (fun i => pushCode 1 n (v i)),?_,?_⟩
    · rintro (x|x) (y|y) <;> simp only [Sum.elim_inl,Sum.elim_inr,MarkedTree.xenology,ha,hb,
        push_same,a,b,push_other 0 1 (by decide),push_other 1 0 (by decide)]
    · rintro (x|x) <;> simp only [Sum.elim_inl,Sum.elim_inr,MarkedTree.active,a,b,push_empty]

/-- `lem:trees` Every marked binary tree admits prefix codes. -/
theorem binary_coded (h : Binary R) : Coded R := by
  obtain ⟨s,lab,t,eq⟩ := h
  obtain ⟨q,d,_⟩ := code_binary t
  refine ⟨q ∘ lab.symm,fun x y => ?_⟩
  simpa only [Function.comp_apply,← eq,lab.apply_symm_apply] using d (lab.symm x) (lab.symm y)

end FitchEditing
