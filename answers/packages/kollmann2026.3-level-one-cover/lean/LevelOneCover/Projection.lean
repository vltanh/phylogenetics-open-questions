module

public import LevelOneCover.Examples

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

/-- `thm:pointwise` -/
theorem projection_of_display (B H M : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) :
    (B.fill x H).TreeDisplay M ↔
      (B.TreeDisplay M ∧ x ∉ M.leaves) ∨
      ∃ T U, B.TreeDisplay T ∧ H.TreeDisplay U ∧ x ∈ T.leaves ∧ M = T.fill x U := by
  exact l.trees h g

/-- `thm:pointwise` -/
theorem occupied_cut (b : Bool) (B H T U : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) (m : x ∈ T.leaves) :
    Joint b (B.fill x H) (T.fill x U) ↔ Joint b B T ∧ Joint true H U := by
  have d := (l.trees h g).mpr (.inr ⟨_,_,t,u,m,rfl⟩)
  have a := l.phylo h g
  exact (survivor_alignment b _ _ a (a.display d.display) d.display.leaves).trans
    ((l.frame h g r t u m).parts.trans (and_congr
      (survivor_alignment b _ _ h (h.display t.display) t.display.leaves).symm
      (survivor_alignment true _ _ g (g.display u.display) u.display.leaves).symm))

/-- `thm:pointwise` -/
theorem orchard_cut (b : Bool) (B H : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    (∃ S, Row b (B.fill x H) S) ↔ (∃ S, Row b B S) ∧ (∃ S, Row true H S) := by
  obtain ⟨y,a⟩ := g.toClean.leaves
  have eq := occupied_cut b B H (tip x) (tip y) x l h g r
    (h.tip l.hole) (g.tip a) (by simp)
  rw [fill_tip] at eq
  have singleton (v : ℕ) : (tip v).arcs = ∅ := rfl
  simpa only [Joint,tip_walk,singleton,and_true] using eq

/-- `thm:pointwise` -/
theorem vacant_cut (b : Bool) (B H T : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (m : x ∉ T.leaves) :
    Joint b (B.fill x H) T ↔ Joint b B T ∧ (∃ S, Row true H S) := by
  have d := (l.trees h g).mpr (.inl ⟨t,m⟩)
  have p := h.display t.display
  have f := l.skips h g r t m
  constructor
  · rintro ⟨S,s,q⟩
    obtain ⟨I,i,j,_⟩ := f.project (s.align (l.phylo h g) p d.display.leaves q) le_rfl
    exact ⟨⟨_,i,j⟩,((orchard_cut b _ _ _ l h g r).mp ⟨_,s⟩).2⟩
  rintro ⟨⟨S,s,q⟩,I,i⟩
  obtain ⟨J,j,k,_⟩ := f.compose (s.align h p t.display.leaves q) i
  exact ⟨J,j,k⟩

/-- `cor:least` -/
theorem first_failure_at_cut (b : Bool) (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    (TestedThrough b (B.fill x H) (k - 1) ∧ ¬TestedThrough b (B.fill x H) k) ↔
      (TestedThrough b B (k - 1) ∧ TestedThrough true H (k - 1)) ∧
      (¬TestedThrough b B k ∨ ¬TestedThrough true H k) := by
  rw [bounded_cut_factorization b B H x (k-1) l h g r,
    bounded_cut_factorization b B H x k l h g r,not_and_or]

/-- `cor:least` -/
theorem least_failure_projection (b : Bool) (B H T U : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x)
    (t : B.TreeDisplay T) (u : H.TreeDisplay U) (m : x ∈ T.leaves)
    (f : ¬ Joint b (B.fill x H) (T.fill x U))
    (q : TestedThrough b (B.fill x H) ((T.fill x U).leaves.card - 1)) :
    (U.leaves.card = 1 ∧ ¬ Joint b B T) ∨ (T.leaves.card = 1 ∧ ¬ Joint true H U) := by
  have a := (l.frame h g r t u m).out.count
  have d := card_pos.mpr (h.display t.display).toClean.leaves
  have e := card_pos.mpr (g.display u.display).toClean.leaves
  rw [occupied_cut b _ _ _ _ _ l h g r t u m] at f
  by_cases p : Joint b B T
  · have s : ¬ Joint true H U := fun a => f ⟨p,a⟩
    right
    refine ⟨?_,s⟩
    by_contra n
    obtain ⟨_,c⟩ := (bounded_cut_factorization b B H x ((T.fill x U).leaves.card - 1) l h g r).mp q
    exact s (c U (u.shows g) (by omega))
  left
  refine ⟨?_,p⟩
  by_contra n
  obtain ⟨c,_⟩ := (bounded_cut_factorization b B H x ((T.fill x U).leaves.card - 1) l h g r).mp q
  exact p (c T (t.shows h) (by omega))

end
end LevelOneCover
