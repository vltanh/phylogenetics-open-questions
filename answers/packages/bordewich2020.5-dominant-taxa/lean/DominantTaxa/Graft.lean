module
public import DominantTaxa.Splice
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {A : Nodes} {J : ℕ → ℕ}

def graft (B : Nodes) (L J : ℕ → ℕ) (a : ℕ) := if a ∈ B then J a else L a
def replaceLabel (B : Nodes) (x a : ℕ) := if a ∈ B then x else a

theorem Bridge.loose (x : ℕ) (t : Bridge V W E F r (L x) s)
    (p : Loose V E r (insert x A) L) (q : Loose W F s B J) (d : Disjoint A B)
    (l : x ∈ B) :
    Loose (V ∪ W) (attach E F (L x) s) r (A ∪ B) (graft B L J) := by
  have tip := p.sinks _ (mem_insert_self _ _)
  refine ⟨t.rooted,?_,?_,?_⟩
  · intro a i
    rcases mem_union.mp i with j|j
    · rw [t.parent_left j]
      by_cases o : a = L x
      · rw [o,t.kids_tip tip.2.2,card_singleton]
        have := tip.2.1
        omega
      rw [t.kids_left j o]
      exact p.deg _ j
    rw [t.kids_right j]
    have := q.deg _ j
    by_cases z : a = s
    · subst a
      rw [t.parent_root,card_singleton]
      omega
    rw [t.parent_right j z]
    exact this
  · intro i h j g e
    change i ∈ A ∪ B at h
    change j ∈ A ∪ B at g
    unfold graft at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact q.inject a b e
    · have y := (p.sinks j (mem_insert_of_mem ((mem_union.mp g).resolve_right b))).1
      exact (t.apart y (e ▸ (q.sinks i a).1)).elim
    · have y := (p.sinks i (mem_insert_of_mem ((mem_union.mp h).resolve_right a))).1
      exact (t.apart y (e.symm ▸ (q.sinks j b).1)).elim
    exact p.inject (mem_insert_of_mem ((mem_union.mp h).resolve_right a))
      (mem_insert_of_mem ((mem_union.mp g).resolve_right b)) e
  intro i j
  unfold graft
  split
  next b =>
    obtain ⟨v,m,h⟩ := q.sinks i b
    rw [t.kids_right v]
    refine ⟨mem_union_right _ v,?_,h⟩
    by_cases a : J i = s
    · rw [a,t.parent_root,card_singleton]
    rw [t.parent_right v a]
    exact m
  next b =>
    have y := (mem_union.mp j).resolve_right b
    have u : i ∈ insert x A := mem_insert_of_mem y
    have z : L i ≠ L x := fun e =>
      disjoint_left.mp d y ((p.inject u (mem_insert_self _ _) e).symm ▸ l)
    obtain ⟨v,m,h⟩ := p.sinks _ u
    rw [t.parent_left v,t.kids_left v z]
    exact ⟨mem_union_left _ v,m,h⟩

theorem Bridge.outer (t : Bridge V W E F r (L x) s)
    (p : Loose V E r (insert x A) L) (q : Loose W F s B J)
    (i : a ∈ A ∪ B) (j : b ∈ A ∪ B) (l : c ∈ A ∪ B)
    (z : seen V E r (L (replaceLabel B x a)) (L (replaceLabel B x b)) (L (replaceLabel B x c))) :
    seen (V ∪ W) (attach E F (L x) s) r (graft B L J a) (graft B L J b) (graft B L J c) := by
  obtain ⟨y,H,g,u,v,w⟩ := z
  obtain ⟨K,h,m,n⟩ := t.extend g
  have eq (a) (d : a ∈ A ∪ B) : K (graft B L J a) ↔ H (L (replaceLabel B x a)) := by
    unfold graft replaceLabel
    split
    next o => exact n _ (q.sinks _ o).1
    next o => exact m _ (p.sinks _ (mem_insert_of_mem ((mem_union.mp d).resolve_right o))).1
  exact ⟨_,K,h,(eq _ i).mpr u,(eq _ j).mpr v,fun y => w ((eq _ l).mp y)⟩

end DominantTaxa
