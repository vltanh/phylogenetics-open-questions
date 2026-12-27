module

public import TreeThresholds.Build

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {i : Input X} {p q : Label X} {μ : Profile X}

variable {k : ℕ} {s t : Finset X}

variable [Fintype X]

/-- `thm:class` Vertex counts can vary over a fixed class of finite diagrams. -/
theorem family_criterion (i : Input X) (N : ∀ n, Diagram X (Fin n) → Prop) :
    (∃ n G, N n G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ, Admissible i μ ∧ ∃ n C l G, N n G ∧ G.Local i μ C l := by
  constructor
  · rintro ⟨n,G,hn,h⟩
    obtain ⟨r,μ,a,C,l,G,hG,t⟩ := (class_criterion i (N n)).mp ⟨G,hn,h⟩
    exact ⟨r,μ,a,n,C,l,G,hG,t⟩
  rintro ⟨r,μ,a,n,C,l,G,hG,t⟩
  exact ⟨n,(class_criterion i (N n)).mpr ⟨r,μ,a,C,l,G,hG,t⟩⟩

lemma all_closed_good (a : Admissible i μ) (hs : s.Nonempty) (hc : ClosedAt i μ s) :
    Good i μ (Fintype.card (Finset X)) s := by
  classical
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    let B := (univ : Finset (Finset X)).filter
      (fun t => t.Nonempty ∧ t ⊂ s ∧ ClosedAt i μ t)
    refine .grow s B hs hc (card_le_univ _) ?_ ?_ ?_
    · exact fun _ ht => (mem_filter.mp ht).2.2.1
    · intro p hp sub hn
      have hps := hc _ hp sub
      have ne := (card_pos.mp p.property.1).mono (a.endpoints p hp)
      exact ⟨μ p,mem_filter.mpr ⟨mem_univ _,ne,Finset.ssubset_iff_subset_ne.mpr ⟨hps,hn⟩,
        a.closed p hp⟩,a.endpoints p hp⟩
    intro t ht
    obtain ⟨ne,lt,cl⟩ := (mem_filter.mp ht).2
    exact ih t.card (he ▸ card_lt_card lt) ne cl rfl

variable [Nonempty X]

/-- `thm:branch` No degree restriction is needed for a supported source tuple. -/
theorem canonical_cover (i : Input X) (hc : i.comparable = ∅) :
    Residual i ↔ BoundedRealization i (Fintype.card (Finset X)) := by
  rw [branch_criterion]
  constructor
  · intro h
    have a := tuple_profile i hc h
    exact ⟨_,a,all_closed_good a univ_nonempty (fun _ _ _ => subset_univ _)⟩
  rintro ⟨μ,a,_⟩
  exact residual_tests i μ a

end TreeThresholdsDraft.Proof
