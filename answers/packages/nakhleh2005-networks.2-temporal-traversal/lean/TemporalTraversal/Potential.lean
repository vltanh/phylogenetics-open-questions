module

public import TemporalTraversal.Normalize

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

def Minimal (U A : Family X) : Prop := ∀ u ∈ U, ∀ v ∈ A, v ⊆ u → v = u

omit [DecidableEq X] in
lemma minimal (p : Private A) (s : B ⊆ A) : Minimal B A := by
  intro u hu v hv h
  obtain ⟨x,i,j⟩ := p v hv
  exact (j _ (s hu) (h i)).symm

lemma Minimal.fuse {U : Family X} (g : Minimal U A) (i : a ∈ A) (j : b ∈ A) (ne : a ≠ b)
    (u : Cluster X) (m : u ∈ U) : ¬ a ∪ b ⊆ u := by
  intro h
  have q := union_subset_iff.mp h
  exact ne ((g u m _ i q.1).trans (g u m _ j q.2).symm)

lemma Minimal.step {U : Family X} (g : Minimal U A) (p : Private A) (f : Step e A B) :
    Minimal U B ∧ B ∩ U ⊆ A ∩ U := by
  suffices ∀ u ∈ U, ∀ v ∈ B, v ⊆ u → v ∈ A by
    refine ⟨fun u h v i j => g u h v (this u h v i j) j,?_⟩
    intro u m
    obtain ⟨v,h⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨this u h u v (Subset.refl _),h⟩
  intro u h v i j
  rcases f.unpack p with ⟨a,b,t,_,s,rfl,rfl⟩|⟨a,b,c,t,_,s,rfl,rfl⟩
  · have n := s.1
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    simp only [List.mem_toFinset,List.mem_cons] at i ⊢
    rcases i with rfl|i
    · exact (g.fuse (by simp) (by simp) n.1.1 u h j).elim
    exact Or.inr (.inr i)
  have n := s.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  simp only [List.mem_toFinset,List.mem_cons] at i ⊢
  rcases i with rfl|rfl|i
  · exact (g.fuse (by simp) (by simp) n.1.2.1 u h j).elim
  · exact (g.fuse (by simp) (by simp) n.2.1.1 u h j).elim
  exact Or.inr (.inr (.inr i))

def visits (U : Family X) (s : List (Family X)) : ℕ := (s.map fun A => (A ∩ U).card).sum

lemma Minimal.budget {U : Family X} (g : Minimal U A) (p : Private A) (f : Step e A B) :
    (A ∩ U).card ≤ 3 + (B ∩ U).card ∧ (B ∩ U).card ≤ (A ∩ U).card := by
  have sub : (A ∩ U) \ (B ∩ U) ⊆ A \ B := by
    intro x i
    simp only [mem_sdiff,mem_inter] at i ⊢
    tauto
  have h := f.drops p
  have a : (A \ B).card ≤ 3 := by split at h <;> omega
  exact ⟨card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ((card_le_card sub).trans a) _),
    card_le_card (g.step p f).2⟩

lemma InTier.peel (h : InTier A k (B :: C :: r)) :
    A = B ∧ ∃ e j, Step e A C ∧ InTier C j (C :: r) ∧ k = j + credit e := by
  obtain ⟨_,c,rfl⟩ := h
  cases c with
  | cons t u => exact ⟨rfl,_,_,t,⟨_,u,rfl⟩,count_event ..⟩

lemma visits_one {U : Family X} {l : List (Family X)} (g : Minimal U A) (p : Private A)
    (x : InTier A k (A :: (l ++ B :: s))) (y : InTier A m (A :: (l ++ C :: s))) :
    (B ∩ U).card ≤ 3 + (C ∩ U).card := by
  induction l generalizing A k m with
  | nil =>
    obtain ⟨_,_,_,xb,_⟩ := x.peel
    obtain ⟨_,_,_,yc,_⟩ := y.peel
    exact (g.budget p xb).2.trans (g.budget p yc).1
  | cons a t ih =>
    obtain ⟨_,_,_,f,h,_⟩ := x.peel
    obtain ⟨_,_,_,_,j,_⟩ := y.peel
    exact ih (g.step p f).1 (Proof.step_private _ _ _ p f).1 h j

lemma visits_diff {U : Family X} (p : Private A) (sub : U ⊆ A) (f : Free A s r) :
    visits U s ≤ 3 + visits U r := by
  obtain ⟨⟨_,x⟩,⟨_,y⟩,l,t,B,C,ne,_,_,rfl,rfl⟩ := f
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨_,e⟩ := x.form
    have h : a = A := (List.cons.inj e).1
    subst a
    have b := visits_one (minimal p sub) p (l:=l) (B:=B) (C:=C) (s:=t) x y
    unfold visits
    simp only [List.cons_append,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    omega

lemma free_rev (f : Route (Free A) n s r) : Route (Free A) n r s := by
  induction f with
  | stay => exact .stay ..
  | advance q _ ih => exact ih.join (.single ⟨q.2.1,q.1,q.2.2.symm⟩)

lemma visits_length {U : Family X} (p : Private A) (sub : U ⊆ A) (f : Route (Free A) n s r) :
    visits U s ≤ 3*n + visits U r := by
  induction f with
  | stay => omega
  | advance q _ ih => exact (visits_diff p sub q).trans (by omega)
end TemporalTraversal
