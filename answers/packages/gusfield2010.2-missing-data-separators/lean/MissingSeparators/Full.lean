module

public import MissingSeparators.BoundDefs
public import MissingSeparators.Extras

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical

variable {V : Type} {R : V → V → Prop} {S U : Set V} {s t z : V}

theorem Avoid.weak (sub : U ⊆ S) (h : Avoid R S s t) : Avoid R U s t := by
  induction h with
  | here a => exact .here (fun q => a (sub q))
  | step a b _ ih => exact .step (fun q => a (sub q)) b ih

theorem Avoid.restore (a : s ∉ S) (p : Avoid R (S \ {z}) s t) :
    Avoid R S s t ∨ ∃ u, Avoid R S s u ∧ R u z := by
  induction p with
  | here _ => exact .inl (.here a)
  | @step x y w hx e p ih =>
    by_cases b : y ∈ S
    · have same : y = z := by
        by_contra neq
        exact p.start_not_mem ⟨b,neq⟩
      exact .inr ⟨x,.here a,same ▸ e⟩
    rcases ih b with d|⟨u,h,k⟩
    · exact .inl (.step a e d)
    · exact .inr ⟨u,.step a e h,k⟩

theorem minimal_full (h : MinimalSeparator R S s t) : FullAt R S s := by
  intro z hz
  exact (Avoid.restore h.1 (h.2.2.2 _ (Set.sdiff_singleton_ssubset.mpr hz))).resolve_left h.2.2.1

theorem minimal_reverse (symm : ∀ a b, R a b → R b a)
    (h : MinimalSeparator R S s t) : MinimalSeparator R S t s :=
  ⟨h.2.1,h.1,fun p => h.2.2.1 (p.reverse symm),
   fun U sub => (h.2.2.2 U sub).reverse symm⟩

/-- `lem:full` Two distinct full components characterize minimal separation of their representatives. -/
theorem full_criterion (symm : ∀ a b, R a b → R b a) (S : Set V) (s t : V) :
    MinimalSeparator R S s t ↔
      s ∉ S ∧ t ∉ S ∧ ¬Avoid R S s t ∧ FullAt R S s ∧ FullAt R S t := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,minimal_full h,minimal_full (minimal_reverse symm h)⟩
  · rintro ⟨a,b,d,f,g⟩
    refine ⟨a,b,d,fun U sub => ?_⟩
    obtain ⟨z,hz,no⟩ := Set.exists_of_ssubset sub
    obtain ⟨x,p,e⟩ := f z hz
    obtain ⟨y,q,k⟩ := g z hz
    have path : Avoid R U x y :=
      .step (p.reverse symm |>.weak sub.1).start_not_mem e
        (.step no (symm y z k) (.here (q.reverse symm |>.weak sub.1).start_not_mem))
    exact (p.weak sub.1).trans (path.trans ((q.reverse symm).weak sub.1))

end MissingSeparators
