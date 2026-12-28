module

public import MasnHardness.Routes

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}
variable {A B C : Set (Point q t)} {x y z : Point q t}
  {s l r : Form (Token q t)} {hq : 0 < q} {h : DegreeThree M}
open Point

def free (R : List (Slot q)) (L : List (Triple q)) : Set (Point q t) :=
  {x | source x = none ∨ (∃ i ∈ R, source x = some (.inl i)) ∨
    ∃ e ∈ L, ∃ c, source x = some (.inr (c,port e c))}

variable {R : List (Slot q)} {L L' : List (Triple q)}

lemma spine_free (R : List (Slot q)) (L : List (Triple q)) :
    (spine i : Point q t) ∈ free R L := Or.inl rfl

lemma free_mono (g : L' ⊆ L) : free R L' ⊆ (free (i::R) L : Set (Point q t)) := by
  intro x m
  rcases m with m|⟨j,v,e⟩|⟨f,v,c,e⟩
  · exact Or.inl m
  · exact Or.inr (Or.inl ⟨j,List.mem_cons_of_mem _ v,e⟩)
  · exact Or.inr (Or.inr ⟨f,g v,c,e⟩)

lemma bank_sub (g : L' ⊆ L) : bank i L' ⊆ (free (i::R) L : Set (Point q t)) := by
  intro x m
  rcases m with m|⟨f,v,c,e⟩
  · exact Or.inr (Or.inl ⟨_,List.mem_cons_self,m⟩)
  · exact Or.inr (Or.inr ⟨f,g v,c,e⟩)

lemma bank_fresh (n : i ∉ R)
    (h : ∀ e ∈ L', ∀ f ∈ L, ∀ c, port e c ≠ port f c) :
    Disjoint (bank i L' : Set (Point q t)) (free R L) := by
  apply Set.disjoint_left.mpr
  intro x p g
  rcases p with m|⟨e,he,c,m⟩ <;> rcases g with g|⟨j,hj,g⟩|⟨f,hf,d,g⟩ <;> rw [m] at g
  · simp at g
  · have r := Sum.inl.inj (Option.some.inj g)
    exact n (r.symm ▸ hj)
  · simp at g
  · simp at g
  · simp at g
  · obtain ⟨rfl,k⟩ := Prod.mk.inj (Sum.inr.inj (Option.some.inj g))
    exact h _ he _ hf _ k

lemma trail_different (hq : 0 < q) (i : Slot t) :
    ¬Reach (board hq t) (Point.follow i) (.tip (.guard i)) := by
  intro h
  rcases h.cases_tail with e|⟨z,m,y⟩
  · unfold Point.follow at e
    split at e <;> simp at e
  · have g := source_edge.mp y
    rw [sources,mem_singleton] at g
    subst z
    have v : Edge (board hq t) (.trail i) (Point.follow i) := board_step (by simp [output])
    exact (board hq t).acyclic _ (edge_reach_strict v m)

lemma trail_route (hq : 0 < q) (i : Slot t) :
    Span (board hq t) (free R L) (.trail i) (tailForm q t i.val) := by
  have g : Span (board hq t) (free R L) (Point.follow i) (tailForm q t (i.val+1)) := by
    unfold Point.follow
    split
    next h =>
      rw [← adv_eq h]
      exact trail_route hq (advance i)
    next h =>
      obtain rfl := last_eq h
      rw [Fin.val_last,tail_end]
      exact .tip (Or.inl rfl) rfl
  rw [tail_eq]
  refine .fork (v:=tip (.guard i)) (w:=Point.follow i) (B:={tip (.guard i)}) (C:=free R L \ {tip (.guard i)})
    (Or.inl rfl) (board_step (by simp [output])) (board_step (by simp [output]))
    (Set.singleton_subset_iff.mpr (Or.inl rfl)) Set.sdiff_subset
    (Set.disjoint_left.mpr fun _ m v => v.2 m) (.tip (Set.mem_singleton _) rfl) ?_
  apply g.localized
  intro y hy r
  refine ⟨hy,?_⟩
  rintro rfl
  exact trail_different hq i r
termination_by t-i.val
decreasing_by rw [adv_eq (i:=i) (by assumption)];omega

end
end MasnHardnessChallenge
