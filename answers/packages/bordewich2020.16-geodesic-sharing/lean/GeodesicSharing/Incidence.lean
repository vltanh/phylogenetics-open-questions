module
public import GeodesicSharing.Triangle
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y z w u : V} {i j : Nat} {p q r : Pair} {E : Finset Pair}

def meets (p q : Pair) := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2
def ends (p : Pair) (x y : V) := (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)

theorem cut_star {F : V → Prop} (a : meets p q) (b : meets p r) (c : meets q r)
    (u : cutsPair F p) (v : cutsPair F q) (w : cutsPair F r) :
    ∃ x y z t, ends p x y ∧ ends q x z ∧ ends r x t := by
  have k : (p.1 = q.1 ∨ p.1 = q.2) ∧ (p.1 = r.1 ∨ p.1 = r.2) ∨
      (p.2 = q.1 ∨ p.2 = q.2) ∧ (p.2 = r.1 ∨ p.2 = r.2) := by
    unfold meets at a b c
    unfold cutsPair at u v w
    grind
  have t (x : V) (l : Pair) (h : x = l.1 ∨ x = l.2) : ∃ y, ends l x y := by
    rcases h with rfl|rfl
    · exact ⟨_,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,.inr ⟨rfl,rfl⟩⟩
  rcases k with ⟨m,n⟩|⟨m,n⟩
  · obtain ⟨_,i⟩ := t _ _ m
    obtain ⟨_,j⟩ := t _ _ n
    exact ⟨p.1,p.2,_,_,.inl ⟨rfl,rfl⟩,i,j⟩
  obtain ⟨_,i⟩ := t _ _ m
  obtain ⟨_,j⟩ := t _ _ n
  exact ⟨p.2,p.1,_,_,.inr ⟨rfl,rfl⟩,i,j⟩

theorem ends.mem {X : Finset V} (a : ends p x y) (h : p ∈ pairs X) :
    x ∈ X ∧ y ∈ X ∧ x ≠ y := by
  have n := pair_ne h
  have m := mem_pairs.mp h
  unfold ends at a
  grind

theorem ends.distinct {X : Finset V} (a : ends p x y) (b : ends q x z)
    (h : p ∈ pairs X) (k : q ∈ pairs X) (ne : p ≠ q) : y ≠ z := by
  have l := (mem_pairs.mp h).2.2
  have r := (mem_pairs.mp k).2.2
  unfold ends at a b
  intro eq
  apply ne
  exact Prod.ext (by grind) (by grind)

theorem ends.shared (a : ends p x y) (b : ends q x z) (h : interacts (hamming D.w) p q) :
    (delta x y ∩ delta x z).Nonempty := by
  by_contra n
  have d := ham_shared D.w x y z
  rw [not_nonempty_iff_eq_empty.mp n,sum_empty,add_zero,add_zero] at d
  have k := h.2.2
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at k
  all_goals
    simp only [ham_self,add_zero,zero_add] at k
    grind [ham_symm]

theorem shared_bit (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) (hw : w ∈ D.X)
    (a : (delta x y ∩ delta x z).Nonempty)
    (b : (delta x y ∩ delta x w).Nonempty)
    (c : (delta x z ∩ delta x w).Nonempty) :
    ∃ i, i ∈ delta x y ∧ i ∈ delta x z ∧ i ∈ delta x w := by
  have m : ({y,z,w} : Finset V) ⊆ D.X :=
    insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw))
  obtain ⟨u,p,v,q,r⟩ := common_pair D x {y,z,w} hx m ⟨y,by simp⟩
  have yy := a.mono inter_subset_left
  have zz := a.mono inter_subset_right
  have ww := c.mono inter_subset_right
  have n : (delta x u ∩ delta x v).Nonempty := by
    simp only [mem_insert,mem_singleton] at p q
    rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
      first | assumption | rwa [inter_self] | rwa [inter_comm]
  rw [← r] at n
  obtain ⟨i,k⟩ := n
  have f := (mem_filter.mp k).2
  exact ⟨i,f y (by simp),f z (by simp),f w (by simp)⟩

end GeodesicSharing
