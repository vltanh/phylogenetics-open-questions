module

public import LocalCompletions.Blocks

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {V : Type*}

theorem ranking [Fintype V] (G : V → V → Prop) :
    TwoAcyclic G ↔ ∃ c r, Increases G c r := by
  classical
  constructor
  · rintro ⟨c, ac⟩
    let prev (x : V) := Finset.univ.filter (fun y => Relation.TransGen (monoArc G c) y x)
    refine ⟨c, fun x => (prev x).card, fun x y h e => Finset.card_lt_card ?_⟩
    have a : monoArc G c x y := ⟨h,e⟩
    have sub : prev x ⊆ prev y := by
      intro z hz
      simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact hz.tail a
    refine (Finset.ssubset_iff_of_subset sub).mpr ⟨x, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single a⟩
    · exact fun h => ac x (Finset.mem_filter.mp h).2
  · rintro ⟨c, r, inc⟩
    have mono {x y : V} (h : Relation.TransGen (monoArc G c) x y) : r x < r y := by
      induction h with
      | single e => exact inc _ _ e.1 e.2
      | tail _ e ih => exact lt_trans ih (inc _ _ e.1 e.2)
    exact ⟨c, fun x h => lt_irrefl _ (mono h)⟩

theorem root_relax [LinearOrder C] {U : Partial R C} (h : Satisfiable U) : FreeRoot U := by
  obtain ⟨X,hc,hs⟩ := h
  refine ⟨X, fun _ => false, hc, ?_⟩
  have eq : orient X (fun _ => false) = X := by funext r j; simp [orient]
  rw [eq]
  exact hs

end LocalCompletions
