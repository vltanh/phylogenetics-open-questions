module
public import TransferRatio.Plug
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


variable {z : Block}

structure Joint (t : Tree) (b c z : Block) : Prop where
  ok : t.leaves.Nodup
  dis : Disjoint b c
  sub : z ⊆ c
  left : b ∈ t.restriction (b ∪ c)
  right : z ∈ t.restriction (b ∪ c)
  both : b ∪ z ∈ t.restriction (b ∪ c)

theorem trace_nonempty (i : a ∈ t.restriction b) : a.Nonempty :=
  ne_empty_iff_nonempty.mp (restriction_mem.mp i).1

namespace Joint
variable (h : Joint t b c z)
include h

theorem small (i : w ∈ t.restriction b) : w ∈ t.restriction (b ∪ c) := by
  obtain ⟨v,j,rfl⟩ := trace_lift (subset_union_left (s₂ := c)) i
  rcases nested_cut h.ok j h.left with k|k|k
  · rwa [inter_eq_left.mpr k]
  · rw [inter_eq_right.mpr k];exact h.left
  exact (overlap (trace_nonempty i) k).elim

theorem lower (i : w ∈ t.restriction (b ∪ c)) (d : Disjoint w b) :
    w ∩ c = w ∧ ¬z ⊂ w := by
  have s : w ⊆ c := by
    intro x j
    exact (mem_union.mp (restricted_sub i j)).resolve_left (disjoint_left.mp d j)
  refine ⟨inter_eq_left.mpr s,?_⟩
  intro k
  obtain ⟨x,m⟩ := trace_nonempty h.left
  obtain ⟨y,n⟩ := trace_nonempty h.right
  rcases nested_cut h.ok i h.both with e|e|e
  · exact k.2 (fun _ j => (mem_union.mp (e j)).resolve_left (disjoint_left.mp d j))
  · exact disjoint_left.mp d (e (mem_union_left _ m)) m
  exact disjoint_left.mp e (k.1 n) (mem_union_right _ n)

theorem upper (i : w ∈ t.restriction (b ∪ c)) (s : b ⊆ w) (m : (w ∩ c).Nonempty) :
    w = b ∪ (w ∩ c) ∧ z ⊆ w ∩ c := by
  have e : w = b ∪ (w ∩ c) := by
    rw [← inter_eq_right.mpr s,← inter_union_distrib_left,inter_eq_left.mpr (restricted_sub i)]
  refine ⟨e,subset_inter ?_ h.sub⟩
  obtain ⟨x,j⟩ := trace_nonempty h.left
  rcases nested_cut h.ok h.both i with k|k|k
  · exact subset_union_right.trans k
  · obtain ⟨y,n⟩ := m
    obtain ⟨q,l⟩ := mem_inter.mp n
    have a := (mem_union.mp (k q)).resolve_left (disjoint_left.mp h.dis.symm l)
    rcases nested_cut h.ok h.right i with r|r|r
    · exact r
    · exact (disjoint_left.mp h.dis j (h.sub (r (s j)))).elim
    exact (disjoint_left.mp r a q).elim
  exact (disjoint_left.mp k (mem_union_left _ j) (s j)).elim

theorem lift_lower (i : w ∈ t.restriction c) (a : ¬ z ⊂ w) :
    w ∈ t.restriction (b ∪ c) := by
  obtain ⟨v,j,rfl⟩ := trace_lift (subset_union_right (s₁ := b)) i
  have e := trace_nonempty i
  rcases nested_cut h.ok j h.left with l|l|l
  · exact (overlap e (h.dis.mono_left l)).elim
  · have g := (h.upper j l e).2
    rw [Subset.antisymm (show v ∩ c ⊆ z by
      by_contra x;exact a ⟨g,x⟩) g]
    exact h.right
  rw [(h.lower j l).1]
  exact j

theorem lift_upper (i : w ∈ t.restriction c) (a : z ⊆ w) :
    b ∪ w ∈ t.restriction (b ∪ c) := by
  obtain ⟨v,j,rfl⟩ := trace_lift (subset_union_right (s₁ := b)) i
  have e := trace_nonempty i
  rcases nested_cut h.ok j h.left with l|l|l
  · exact (overlap e (h.dis.mono_left l)).elim
  · rwa [← (h.upper j l e).1]
  obtain ⟨m,g⟩ := h.lower j l
  rw [m] at a ⊢
  have b1 : v ⊆ z := by by_contra x;exact g ⟨a,x⟩
  rw [Subset.antisymm b1 a]
  exact h.both

theorem transport (k : Joint u b c z) (l : t.restriction b = u.restriction b)
    (r : t.restriction c = u.restriction c) :
    t.restriction (b ∪ c) ⊆ u.restriction (b ∪ c) := by
  intro w i
  by_cases m : (w ∩ c).Nonempty
  · have d := subtrace subset_union_right i m
    rw [r] at d
    rcases nested_cut h.ok i h.left with p|p|p
    · exact (overlap m (h.dis.mono_left p)).elim
    · obtain ⟨q,a⟩ := h.upper i p m
      exact q.symm ▸ k.lift_upper d a
    obtain ⟨q,a⟩ := h.lower i p
    rw [q] at d
    exact k.lift_lower d a
  have s : w ⊆ b := by
    intro x j
    exact (mem_union.mp (restricted_sub i j)).resolve_right (fun g => m ⟨_,mem_inter.mpr ⟨j,g⟩⟩)
  have y := subtrace (show b ⊆ b ∪ c from subset_union_left) i
    (by rw [inter_eq_left.mpr s];exact trace_nonempty i)
  rw [inter_eq_left.mpr s,l] at y
  exact k.small y

theorem agree (k : Joint u b c z) (l : t.restriction b = u.restriction b)
    (r : t.restriction c = u.restriction c) :
    t.restriction (b ∪ c) = u.restriction (b ∪ c) :=
  Subset.antisymm (h.transport k l r) (k.transport h l.symm r.symm)

end Joint
end TransferRatio
