module

public import MasnHardness.Groups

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

def corridor : Point q t → Prop
  | .spine _ | .trail _ => True
  | .tip a => a ∈ guards q t
  | _ => False

def finalRun : Point q t → Prop
  | .trail _ => True
  | .tip a => a ∈ guards q t
  | _ => False

def covers (c : Axis) (j : Slot q) : Point q t → Prop
  | .hub d i | .side d i | .tip (.occurrence d i _) => d = c ∧ i = j
  | _ => False

lemma corridor_before (g : Edge (board hq t) x y) (k : corridor y) : corridor x := by
  have b := source_edge.mp g
  cases y with
  | spine i =>
    by_cases e : i = 0
    · simp [sources,e] at b
    · simp [sources,e] at b
      subst x
      trivial
  | trail i =>
    rw [sources,mem_singleton] at b
    subst x
    split <;> trivial
  | tip a =>
    rcases guard_iff.mp k with rfl|⟨i,rfl⟩ <;>
      rw [sources,mem_singleton] at b <;> subst x <;> trivial
  | _ => contradiction

lemma final_after (g : Edge (board hq t) x y) (k : finalRun x) : finalRun y := by
  have b := grid_edge.mp g
  cases x with
  | trail i =>
    rw [output,mem_insert,mem_singleton] at b
    rcases b with rfl|rfl
    · exact guard_iff.mpr (Or.inr ⟨i,rfl⟩)
    · unfold Point.follow
      split
      · trivial
      · exact guard_iff.mpr (Or.inl rfl)
  | _ => contradiction

lemma covers_before (g : Edge (board hq t) x y) (k : covers c i y)
    (ne : y ≠ hub c i) : covers c i x := by
  have b := source_edge.mp g
  cases y with
  | hub d j =>
    obtain ⟨rfl,rfl⟩ := k
    contradiction
  | side d j =>
    rw [sources,mem_singleton] at b
    subst x
    exact k
  | tip a =>
    cases a with
    | occurrence d j p =>
      rw [sources,mem_singleton] at b
      subst x
      split <;> exact k
    | _ => contradiction
  | _ => contradiction

lemma board_invariant (D : Set (Point q t)) (p : Point q t → Prop)
    (P : Span (board hq t) A x s) (m : a ∈ s.tags)
    (tip : p (.tip a)) (edge : ∀ u v, Edge (board hq t) u v → v ∈ D → p v → p u)
    (all : A ⊆ D) : p x := by
  induction P with
  | tip _ e =>
    rw [Form.tags,mem_singleton] at m
    subst a
    exact (board_label.mp e).symm ▸ tip
  | pass _ e g ih => exact edge _ _ e (all g.mem) (ih m all)
  | fork _ e f i j _ g k ih it =>
    rw [Form.tags,mem_union] at m
    rcases m with m|m
    · exact edge _ _ e (all (i g.mem)) (ih m (i.trans all))
    · exact edge _ _ f (all (j k.mem)) (it m (j.trans all))

lemma no_guard (P : Span (board hq t) A (.seat i) s) :
    Disjoint s.tags (guards q t) := by
  apply disjoint_left.mpr
  intro a m n
  exact board_invariant A corridor P m n (fun _ _ e _ => corridor_before e) (Set.Subset.refl _)

lemma all_guard (P : Span (board hq t) A (.trail 0) s) :
    s.tags ⊆ guards q t := by
  intro a m
  by_contra n
  exact board_invariant A (fun v => ¬ finalRun v) P m n
    (fun _ _ e _ g k => g (final_after e k)) (Set.Subset.refl _) trivial

lemma charges (P : Span (board hq t) A (.seat i) s)
    (m : receipt h e c ∈ s.tags) : hub c (port e c) ∈ A := by
  by_contra k
  exact board_invariant A (covers c (port e c)) P m ⟨rfl,rfl⟩
    (fun _ _ g w r => covers_before g r (fun eq => k (eq ▸ w))) (Set.Subset.refl _)

end
end MasnHardnessChallenge
