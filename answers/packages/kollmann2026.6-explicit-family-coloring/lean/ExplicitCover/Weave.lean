module

public import ExplicitCover.Sequences

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

inductive Weave (q : Pick) : List Pick → List Pick → List Pick → Prop
  | last : Weave q [] [] [q]
  | left {L R S : List Pick} (p : Pick) : Weave q L R S → Weave q (p::L) R (p::S)
  | right {L R S : List Pick} (p : Pick) : Weave q L R S → Weave q L (p::R) (p::S)

lemma Weave.append (q : Pick) (L R : List Pick) : Weave q L R (L ++ R ++ [q]) := by
  induction L with
  | nil =>
    induction R with
    | nil => exact .last
    | cons p R ih => exact .right p ih
  | cons p L ih => exact .left p ih

structure Schedule (U V : Tree) (S : List Pick) (L R : List Pick)
    (x y : ℕ) (d : Bool) : Prop where
  left : Effective U L
  xmem : U.reduce L = tip x
  right : Effective V R
  ymem : V.reduce R = tip y
  order : Weave (cross x y d) L R S

lemma tip_effective (h : Effective (tip x) S) : S = [] := by
  cases S with
  | nil => rfl
  | cons p S => exact ((show (tip x).pick p ≠ tip x from h.1) rfl).elim

lemma decompose (nd : (fork U V).labels.Nodup) (m : Minimal (fork U V) S) :
    ∃ L R x y d, Schedule U V S L R x y d := by
  induction S generalizing U V with
  | nil => obtain ⟨_,_,k⟩ := m; cases k
  | cons p S ih =>
    obtain ⟨h,z,r⟩ := m
    rw [Effective] at h
    rw [reduce_cons] at r
    obtain ⟨a,b,dis⟩ := nodup.mp nd
    rcases step_parts dis h.1 with ⟨q,e⟩|⟨q,e⟩|⟨x,y,d,rfl,rfl,rfl,e⟩
    · have nd' := (step nd h.1).1
      rw [e] at h r nd'
      obtain ⟨L,R,x,y,d,k⟩ := ih nd' ⟨h.2,z,r⟩
      exact ⟨p::L,R,x,y,d,⟨⟨q,k.left⟩,k.xmem,k.right,k.ymem,.left p k.order⟩⟩
    · have nd' := (step nd h.1).1
      rw [e] at h r nd'
      obtain ⟨L,R,x,y,d,k⟩ := ih nd' ⟨h.2,z,r⟩
      exact ⟨L,p::R,x,y,d,⟨k.left,k.xmem,⟨q,k.right⟩,k.ymem,.right p k.order⟩⟩
    rw [e] at h
    obtain rfl := tip_effective h.2
    exact ⟨[],[],x,y,d,⟨trivial,rfl,trivial,rfl,.last⟩⟩

lemma collapse (x y : ℕ) (d : Bool) :
    (fork (tip x) (tip y)).pick (cross x y d) = tip (win x y d) := by
  cases d <;> simp [cross,pick,win]

lemma Schedule.full (m : Schedule U V S L R x y d) (h : Disjoint U.leaves V.leaves) :
    Effective (fork U V) S ∧ (fork U V).reduce S = tip (win x y d) := by
  obtain ⟨a,b,c,e,f⟩ := m
  induction f generalizing U V with
  | last =>
    simp only [reduce_nil] at b e
    subst U V
    exact ⟨⟨by rw [collapse]; simp,trivial⟩,collapse _ _ _⟩
  | left p _ ih =>
    rw [Effective] at a
    have k := support a.1
    have l := left_step (U := U) (Finset.disjoint_left.mp h k.1) (Finset.disjoint_left.mp h k.2)
    rw [Effective,reduce_cons,l]
    obtain ⟨s,t⟩ := ih (h.mono_left (U.pick_subset p)) a.2 b c e
    exact ⟨⟨fun w => a.1 (fork.inj w).1,s⟩,t⟩
  | right p _ ih =>
    rw [Effective] at c
    have k := support c.1
    have l := right_step (V := V) (Finset.disjoint_right.mp h k.1) (Finset.disjoint_right.mp h k.2)
    rw [Effective,reduce_cons,l]
    obtain ⟨s,t⟩ := ih (h.mono_right (V.pick_subset p)) a b c.2 e
    exact ⟨⟨fun w => c.1 (fork.inj w).2,s⟩,t⟩

def Within (S : List Pick) (X : Finset ℕ) :=
  ∀ p ∈ S, p.1 ∈ X ∧ p.2 ∈ X

lemma Weave.simulate (m : Weave (cross x y d) L R S) (h : Disjoint X Y)
    (lx : Within L X) (ry : Within R Y) (hx : x ∈ X) (hy : y ∈ Y)
    (u : U.leaves ⊆ X) (v : V.leaves ⊆ Y) :
    U.reduce S = U.reduce L ∧ V.reduce S = V.reduce R ∧
    (fork U V).reduce S = (fork (U.reduce L) (V.reduce R)).pick (cross x y d) := by
  induction m generalizing U V with
  | last =>
    have n : x ∉ V.leaves := fun k => Finset.disjoint_left.mp h hx (v k)
    have n' : y ∉ U.leaves := fun k => Finset.disjoint_right.mp h hy (u k)
    cases d
    · exact ⟨miss (.inl n'),miss (.inr n),rfl⟩
    exact ⟨miss (.inr n'),miss (.inl n),rfl⟩
  | left p _ ih =>
    have k := lx p List.mem_cons_self
    have n : p.1 ∉ V.leaves := fun f => Finset.disjoint_left.mp h k.1 (v f)
    have n' : p.2 ∉ V.leaves := fun f => Finset.disjoint_left.mp h k.2 (v f)
    simp only [reduce_cons,left_step n n',miss (.inl n)]
    exact ih (fun q e => lx q (List.mem_cons_of_mem _ e)) ry ((U.pick_subset _).trans u) v
  | right p _ ih =>
    have k := ry p List.mem_cons_self
    have n : p.1 ∉ U.leaves := fun f => Finset.disjoint_right.mp h k.1 (u f)
    have n' : p.2 ∉ U.leaves := fun f => Finset.disjoint_right.mp h k.2 (u f)
    simp only [reduce_cons,right_step n n',miss (.inl n)]
    exact ih lx (fun q e => ry q (List.mem_cons_of_mem _ e)) u ((V.pick_subset _).trans v)

lemma Schedule.simulate (m : Schedule U V S L R x y d) (h : Disjoint U.leaves V.leaves)
    (u : T.leaves ⊆ U.leaves) (v : W.leaves ⊆ V.leaves) :
    T.reduce S = T.reduce L ∧ W.reduce S = W.reduce R ∧
    (fork T W).reduce S = (fork (T.reduce L) (W.reduce R)).pick (cross x y d) :=
  m.order.simulate h (fun _ hp => m.left.members hp) (fun _ hp => m.right.members hp)
    (final_mem m.xmem) (final_mem m.ymem) u v

end ExplicitCover
