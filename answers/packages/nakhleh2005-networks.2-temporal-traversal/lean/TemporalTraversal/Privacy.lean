module

public import TemporalTraversal.Defs

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

def Good (w : List (Cluster X)) : Prop := w.Nodup ∧ Private w.toFinset

lemma Good.change (h : Good w) (p : w.Perm t) : Good t := by
  have eq : w.toFinset = t.toFinset := by ext; simp [p.mem_iff]
  exact ⟨p.nodup_iff.mp h.1,eq ▸ h.2⟩

lemma Good.exchange (h : Good (a :: b :: t)) : Good (b :: a :: t) :=
  h.change (List.Perm.swap ..)

lemma Good.tilt (h : Good (a :: b :: c :: t)) : Good (a :: c :: b :: t) :=
  h.change ((List.Perm.swap ..).cons _)

lemma Good.spin (h : Good (a :: b :: c :: t)) : Good (c :: a :: b :: t) :=
  h.tilt.exchange

lemma Good.next (h : Good (a :: b :: c :: d :: t)) : Good (a :: b :: d :: c :: t) :=
  h.change (((List.Perm.swap ..).cons _).cons _)

lemma Good.fresh (h : Good w) (i : a ∈ w) :
    ∃ x ∈ a, ∀ v ∈ w, x ∈ v → v = a := by
  simpa using h.2 a (by simpa using i)

lemma Good.tree (h : Good (a :: b :: w)) :
    Step .tree (a :: b :: w).toFinset ((a ∪ b) :: w).toFinset := by
  obtain ⟨⟨ne,na⟩,nb,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using h.1
  refine ⟨a,by simp,b,by simp,ne,?_⟩
  simp [ne,na,nb]

lemma Good.retic (h : Good (a :: b :: c :: w)) :
    Step .reticulation (a :: b :: c :: w).toFinset
      ((a ∪ c) :: (b ∪ c) :: w).toFinset := by
  obtain ⟨⟨ab,ac,na⟩,⟨bc,nb⟩,nc,_⟩ := by
    simpa only [List.nodup_cons,List.mem_cons,not_or] using h.1
  refine ⟨a,by simp,c,by simp,b,by simp,ac,ab,Ne.symm bc,?_⟩
  simp [ab,ac,na,union_comm c b]
  rw [insert_comm b c]; simp [Ne.symm bc,nb,nc]
  exact insert_comm ..

lemma Good.combine (h : Good (a :: b :: w)) : Good ((a ∪ b) :: w) := by
  obtain ⟨⟨ab,na⟩,nb,t⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using h.1
  obtain ⟨x,hx,q⟩ := h.fresh (a:=a) (by simp)
  have miss (i) (m : i ∈ w) : x ∉ i := fun k => na (q _ (by simp [m]) k ▸ m)
  constructor
  · refine List.nodup_cons.mpr ⟨fun m => miss _ m (mem_union_left _ hx),t⟩
  simp only [List.toFinset_cons]
  intro i m
  simp only [mem_insert,List.mem_toFinset] at m
  rcases m with rfl|m
  · refine ⟨x,mem_union_left _ hx,?_⟩
    intro d p z
    exact (mem_insert.mp p).resolve_right fun e => miss _ (List.mem_toFinset.mp e) z
  obtain ⟨y,hy,u⟩ := h.fresh (a:=i) (by simp [m])
  refine ⟨y,hy,?_⟩
  intro j n z
  rcases mem_insert.mp n with rfl|n
  · rcases mem_union.mp z with r'|r'
    · exact (na ((u a (by simp) r').symm ▸ m)).elim
    exact (nb ((u b (by simp) r').symm ▸ m)).elim
  exact u j (by simp [List.mem_toFinset.mp n]) z

lemma Good.pair (h : Good (a :: b :: c :: w)) :
    Good ((a ∪ c) :: (b ∪ c) :: w) := by
  obtain ⟨⟨ab,ac,na⟩,⟨bc,nb⟩,nc,t⟩ := by
    simpa only [List.nodup_cons,List.mem_cons,not_or] using h.1
  obtain ⟨x,hx,p⟩ := h.fresh (a:=a) (by simp)
  obtain ⟨y,hy,q⟩ := h.fresh (a:=b) (by simp)
  have nx (i) (m : i ∈ w) : x ∉ i := fun k => na (p _ (by simp [m]) k ▸ m)
  have ny (i) (m : i ∈ w) : y ∉ i := fun k => nb (q _ (by simp [m]) k ▸ m)
  have xb : x ∉ b ∪ c := fun e => (mem_union.mp e).elim
    (fun g => ab (p _ (by simp) g).symm) (fun g => ac (p _ (by simp) g).symm)
  have ya : y ∉ a ∪ c := fun e => (mem_union.mp e).elim
    (fun g => ab (q _ (by simp) g)) (fun g => bc (q _ (by simp) g).symm)
  have xu := mem_union_left c hx
  have yu := mem_union_left c hy
  constructor
  · simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨fun e => xb (e ▸ xu),fun m => nx _ m xu⟩,fun m => ny _ m yu,t⟩
  simp only [List.toFinset_cons]
  intro i m
  simp only [mem_insert,List.mem_toFinset] at m
  rcases m with rfl|rfl|m
  · refine ⟨x,xu,?_⟩
    intro j u z
    rcases mem_insert.mp u with rfl|u
    · rfl
    rcases mem_insert.mp u with rfl|u
    · contradiction
    exact (nx _ (List.mem_toFinset.mp u) z).elim
  · refine ⟨y,yu,?_⟩
    intro j u z
    rcases mem_insert.mp u with rfl|u
    · contradiction
    exact (mem_insert.mp u).resolve_right fun e => ny _ (List.mem_toFinset.mp e) z
  obtain ⟨z,hz,u⟩ := h.fresh (a:=i) (by simp [m])
  have notA : z ∉ a := fun k => na ((u a (by simp) k).symm ▸ m)
  have notB : z ∉ b := fun k => nb ((u b (by simp) k).symm ▸ m)
  have notC : z ∉ c := fun k => nc ((u c (by simp) k).symm ▸ m)
  refine ⟨z,hz,?_⟩
  intro j n f
  rcases mem_insert.mp n with rfl|n
  · simp [notA,notC] at f
  rcases mem_insert.mp n with rfl|n
  · simp [notB,notC] at f
  exact u j (by simp [List.mem_toFinset.mp n]) f
end TemporalTraversal
