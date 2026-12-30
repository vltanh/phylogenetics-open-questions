module

public import TreeThresholds.Clusters

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X V : Type*} {G : Diagram X V} {u v w : V} {x : X} {p : Label X}

variable [DecidableEq X] {i : Input X} {μ : Profile X} {l : Label X → V}
    {C : V → Finset X}

lemma local_descend (k : G.Local i μ C l) (hp : Support i p) (hs : p.val ⊆ C v) :
    G.Reach v (l p) := by
  revert hs
  refine rank_induction G (fun v => p.val ⊆ C v → G.Reach v (l p)) ?_ v
  intro w ih hw
  by_cases he : w = l p
  · exact he ▸ .refl
  obtain ⟨z,e,hz⟩ := k.cover w p hp hw he
  exact (ReflTransGen.single e).trans (ih z e hz)

lemma local_label (k : G.Local i μ C l) (x : X) : G.leaf x = l (single x) := by
  apply sink_dest
  exact local_descend k (supported_single i x) (by rw [k.leaf]; exact Subset.rfl)

lemma local_path (k : G.Local i μ C l) : G.Reach v (G.leaf x) ↔ x ∈ C v := by
  constructor
  · intro h
    exact step_subset k.shrink h (by rw [k.leaf]; exact mem_singleton_self _)
  intro hx
  rw [local_label k]
  exact local_descend k (supported_single _ _) (singleton_subset_iff.mpr hx)

lemma local_least (a : Admissible i μ) (k : G.Local i μ C l) (p : Label X)
    (hp : Support i p) : G.Least p (l p) := by
  refine ⟨?_,fun w hw => local_descend k hp (fun x hx => (local_path k).mp (hw x hx))⟩
  intro x hx
  rw [local_path k,k.marked _ hp]
  exact a.endpoints _ hp hx

lemma local_order (a : Admissible i μ) (k : G.Local i μ C l)
    (p q : Label X) (hp : Support i p) (hq : Support i q) :
    μ p ⊆ μ q ↔ G.Reach (l q) (l p) := by
  constructor
  · intro h
    exact local_descend k hp (by rw [k.marked _ hq];exact (a.endpoints _ hp).trans h)
  intro h
  rw [←k.marked _ hp,←k.marked _ hq]
  exact step_subset k.shrink h

lemma expand_realizes (a : Admissible i μ) (k : G.Local i μ C l) : G.Realizes i :=
  ⟨l,local_least a k,tests_transfer (local_order a k) a.tests⟩

variable [Fintype X]

/-- `thm:class` Incidence and local coverage give the exact realization test. -/
theorem local_criterion (G : Diagram X V) (i : Input X) :
    G.Realizes i ↔ G.Expands i := by
  constructor
  · rintro ⟨l,hl,t⟩
    exact ⟨_,diagram_profile hl t,_,_,diagram_local hl⟩
  rintro ⟨μ,a,C,l,k⟩
  exact expand_realizes a k

/-- `thm:class` The same certificate works within an arbitrary fixed class. -/
theorem class_criterion (i : Input X) (N : Diagram X V → Prop) :
    (∃ G, N G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ, Admissible i μ ∧ ∃ C l G, N G ∧ G.Local i μ C l := by
  constructor
  · rintro ⟨G,hG,r⟩
    obtain ⟨μ,a,C,l,k⟩ := (local_criterion G i).mp r
    exact ⟨residual_tests i μ a,μ,a,C,l,G,hG,k⟩
  rintro ⟨_,μ,a,C,l,G,hG,k⟩
  exact ⟨G,hG,expand_realizes a k⟩

end TreeThresholdsDraft.Proof
