module

public import LocalCompletions.Search

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {V : Type*} [LinearOrder V] [Nonempty V] [Fintype V]

theorem star_equivalence (G : V → V → Prop) [DecidableRel G] (irr : ∀ x, ¬G x x) :
    (TwoAcyclic G ↔ Satisfiable (starMatrix G)) ∧ (FreeRoot (starMatrix G) ↔ TwoAcyclic G) := by
  have toFree := @root_relax (StarRow V) (WithTop V) _ (starMatrix G)
  have fromFree : FreeRoot (starMatrix G) → TwoAcyclic G := by
    rintro ⟨X,z,h,ok⟩
    exact decode irr h ok
  have build : TwoAcyclic G → Satisfiable (starMatrix G) := by
    intro h
    obtain ⟨c,r,inc⟩ := (ranking G).mp h
    exact ⟨realize c r, star_fills inc, star_good c r⟩
  exact ⟨⟨build, fromFree ∘ toFree⟩, ⟨fromFree, toFree ∘ build⟩⟩

omit [Fintype V] in
theorem forced_cost [Fintype (WithTop V)] (G : V → V → Prop) [DecidableRel G]
    (X : Complete (StarRow V) (WithTop V)) (h : Completes (starMatrix G) X)
    (z : WithTop V → Bool) : gallCount X = 1 ∧ gallCount (orient X z) = 1 := by
  have eq : orient X (fun _ => false) = X := by funext r j; simp [orient]
  exact ⟨eq ▸ one_gall h (fun _ => false), one_gall h z⟩

end LocalCompletions
