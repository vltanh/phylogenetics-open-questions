module

public import WickedForests.Law

set_option autoImplicit false

@[expose] public noncomputable section

namespace WickedForests
open Grid

theorem enumerate {fuel m : ℕ} (bound : m < fuel) (t : Tree) :
    t ∈ universeFrom fuel m ↔ Canonical m t := by
  induction fuel generalizing m t with
  | zero => omega
  | succ k ih =>
    rw [universeFrom]
    split
    next h =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact .tip h
      · intro e
        cases e <;> first | rfl | contradiction
    next h =>
      constructor
      · intro e
        obtain ⟨⟨a,b⟩,ab,u⟩ := List.mem_flatMap.mp e
        simp [splits] at ab
        obtain ⟨l,hl,q⟩ := List.mem_flatMap.mp u
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp q
        obtain ⟨_,hb,⟨⟨pa,lt⟩,disjoint⟩,union⟩ := ab
        exact .fork h lt hb pa disjoint union ((ih (by omega) l).mp hl) ((ih (by omega) r).mp hr)
      · intro e
        cases e with
        | tip u => contradiction
        | @fork a b _ l r _ lt hb pa d u hl hr =>
          apply List.mem_flatMap.mpr
          refine ⟨(a,b), ?_, List.mem_flatMap.mpr ⟨l,(ih (by omega) l).mpr hl,
            List.mem_map.mpr ⟨r,(ih (by omega) r).mpr hr,rfl⟩⟩⟩
          simp [splits,hb,pa,lt,d,u,lt.trans hb]

theorem Proofs.universe_exact (n : ℕ) (t : Tree) :
    t ∈ universeOn n ↔ Canonical (2^n-1) t :=
  enumerate (by
    have : 0 < 2^n := by positivity
    omega) t

theorem Proofs.forest_criterion (f : List Tree) : Wicked f ↔ Accept f := by
  simp only [Wicked,Accept,WickedForests.Proofs.joint_criterion]

/-- The value is zero when the catalogue contains no wicked family.
Otherwise a family attains it and all wicked sublists are bounded by it. -/
theorem maximum_spec (basis : List Tree) :
    (∀ f, f.Sublist basis → Wicked f → f.length ≤ maximum basis) ∧
    (maximum basis = 0 ∨ ∃ f, f.Sublist basis ∧ Wicked f ∧ f.length = maximum basis) := by
  constructor
  · intro f sub wicked
    have eq : response f = f.length := ite_eq_left ((Proofs.forest_criterion _).mp wicked)
    have member := List.mem_map.mpr ⟨f,List.mem_sublists.mpr sub,eq⟩
    exact Finset.le_sup (f:=id) (List.mem_toFinset.mpr member)
  · let sizes := (basis.sublists.map response).toFinset
    have h : sizes.Nonempty :=
      ⟨response [],List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨[],List.mem_sublists.mpr (List.nil_sublist _),rfl⟩)⟩
    obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_sup sizes h id
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    change maximum basis = response f at e
    unfold response at e
    split at e
    next yes => exact Or.inr ⟨f,List.mem_sublists.mp hf,(Proofs.forest_criterion _).mpr yes,e.symm⟩
    next => exact Or.inl e

theorem Proofs.exact_maximum (n : ℕ) :
    (∀ f, f.Sublist (universeOn n) → Wicked f → f.length ≤ maximum (universeOn n)) ∧
    (maximum (universeOn n) = 0 ∨ ∃ f, f.Sublist (universeOn n) ∧ Wicked f ∧
      f.length = maximum (universeOn n)) := maximum_spec _

end WickedForests
