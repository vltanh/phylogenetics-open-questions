module

public import CuttableEncoding.Fork

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {l : X ↪ V} {k : X ↪ W} {S : Finset X} {v : V} {a b c x : X}

def Seen (G : SimpleGraph V) (l : X ↪ V) (H : SimpleGraph W) (k : X ↪ W) (a b : X) : Prop :=
  G.Reachable (l a) (l b) ∧ H.Reachable (k a) (k b) ∧ G.dist (l a) (l b) = H.dist (k a) (k b)

lemma Seen.symm (s : Seen G l H k a b) : Seen G l H k b a :=
  ⟨s.1.symm,s.2.1.symm,by rw [dist_comm,dist_comm (G := H),s.2.2]⟩

lemma Seen.flip (s : Seen G l H k a b) : Seen H k G l a b :=
  ⟨s.2.1,s.1,s.2.2.symm⟩

structure Frame (G : SimpleGraph V) (l : X ↪ V) (S : Finset X) : Prop where
  acy : G.IsAcyclic
  small : Thin G
  tip : ∀ x ∈ S, Tip G (l x)

structure Trio (G : SimpleGraph V) (l : X ↪ V) (S : Finset X) (v : V) (a b c : X) :
    Prop extends Fork G v (l a) (l b) (l c) where
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S

lemma Trio.swap (t : Trio G l S v a b c) : Trio G l S v b a c :=
  ⟨t.toFork.swap,t.hb,t.ha,t.hc⟩

lemma Trio.turn (t : Trio G l S v a b c) : Trio G l S v b c a :=
  ⟨t.toFork.turn,t.hb,t.hc,t.ha⟩

lemma Trio.diff (t : Trio G l S v a b c) : a ≠ b := fun e => t.ne (congrArg l e)

structure Supported (G : SimpleGraph V) (l : X ↪ V) (H : SimpleGraph W) (k : X ↪ W)
    (S : Finset X) : Prop where
  frame : Frame G l S
  pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Reachable (l a) (l b) →
    ∃ c ∈ S, a ≠ c ∧ Seen G l H k a c
  cover : ∀ v a b c, Trio G l S v a b c →
    ∃ i j t, Trio G l S v i j t ∧ Seen G l H k i j ∧
      Seen G l H k i t ∧ Seen G l H k j t

def Alone (G : SimpleGraph V) (l : X ↪ V) (S : Finset X) (v : V) (a : X) : Prop :=
  ∀ x ∈ S, G.Reachable v (l x) → a ≠ x →
    G.dist (l a) (l x) = G.dist v (l a) + G.dist v (l x)

lemma Alone.member {d : X} (h : Alone G l S v d) (hd : G.Reachable v (l d))
    (ne : v ≠ l d) (f : Frame G l S) (t : Trio G l S v a b c) :
    d = a ∨ d = b ∨ d = c := by
  rcases t.hit f.small hd ne with hs|hs|hs
  · exact Or.inl (by_contradiction fun hn => hs.ne (h a t.ha t.ra hn))
  · exact Or.inr (Or.inl (by_contradiction fun hn => hs.ne (h b t.hb t.rb hn)))
  · exact Or.inr (Or.inr (by_contradiction fun hn => hs.ne (h c t.hc t.rc hn)))

lemma frame_trio [Fintype V] (f : Frame G l S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (rb : G.Reachable (l a) (l b))
    (rc : G.Reachable (l a) (l c)) : ∃ v, Trio G l S v a b c := by
  obtain ⟨v,h⟩ := median_exists f.acy (f.tip _ ha) (f.tip _ hb) (f.tip _ hc)
    (l.injective.ne ab) (l.injective.ne ac) (l.injective.ne bc) rb rc
  exact ⟨v,h,ha,hb,hc⟩

lemma branch_shift [Fintype V] (f : Frame G l S) (t : Trio G l S v a b c)
    (hx : x ∈ S) (rx : G.Reachable v (l x)) (ax : a ≠ x)
    (h : G.dist (l a) (l x) ≠ G.dist v (l a) + G.dist v (l x)) :
    ∃ w, Trio G l S w a x c ∧ G.dist w (l a) < G.dist v (l a) ∧
      G.dist v (l c) < G.dist w (l c) := by
  have xc : x ≠ c := by rintro rfl; exact h t.ac
  obtain ⟨w,u⟩ := frame_trio f t.ha hx t.hc ax t.turn.turn.diff.symm xc
    (t.ra.symm.trans rx) (t.ra.symm.trans t.rc)
  have hxc := fork_other f.acy t.ra t.rc rx t.va t.vc t.ac h
  rw [dist_comm (G := G) (u := l c),u.bc] at hxc
  have hax := t.ra.symm.dist_triangle_left (l x)
  rw [dist_comm (G := G) (u := l a) (v := v)] at hax
  have h1 := t.ac
  have h2 := u.ab
  have h3 := u.ac
  exact ⟨w,u,by omega,by omega⟩

lemma cherry_exists [Fintype V] (f : Frame G l S)
    (someTrio : ∃ v a b c, Trio G l S v a b c) :
    ∃ v a b c, Trio G l S v a b c ∧ Alone G l S v a ∧ Alone G l S v b := by
  classical
  obtain ⟨u,p,q,r,ht⟩ := someTrio
  let T := Finset.univ.filter (fun v => ∃ a b, Trio G l S v a b r)
  have hu : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,q,ht⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image T (fun w => G.dist w (l r)) ⟨u,hu⟩
  obtain ⟨a,b,t⟩ := (Finset.mem_filter.mp hv).2
  have alone (x y : X) (h : Trio G l S v x y r) : Alone G l S v x := by
    intro z hz rz xz
    by_contra bad
    obtain ⟨w,hw,_,lt⟩ := branch_shift f h hz rz xz bad
    exact lt.not_ge (hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,z,hw⟩))
  exact ⟨v,a,b,r,t,alone a b t,alone b a t.swap⟩

lemma witness_through (ok : Supported G l H k S) (t : Trio G l S v a b c)
    (lone : Alone G l S v a) :
    ∃ i j, Trio G l S v a i j ∧ Seen G l H k a i ∧ Seen G l H k a j ∧ Seen G l H k i j := by
  obtain ⟨x,y,z,h,hxy,hxz,hyz⟩ := ok.cover v a b c t
  rcases lone.member t.ra t.va ok.frame h with rfl|rfl|rfl
  · exact ⟨y,z,h,hxy,hxz,hyz⟩
  · exact ⟨x,z,h.swap,hxy.symm,hyz,hxz⟩
  · exact ⟨x,y,h.turn.turn,hxz.symm,hyz.symm,hxy⟩

lemma cherry_seen (ok : Supported G l H k S) (t : Trio G l S v a b c)
    (la : Alone G l S v a) (lb : Alone G l S v b) :
    ∃ z, Trio G l S v a b z ∧ Seen G l H k a b ∧ Seen G l H k a z ∧ Seen G l H k b z := by
  obtain ⟨x,y,h,ha,hb,hc⟩ := witness_through ok t la
  rcases lb.member t.rb t.vb ok.frame h with e|rfl|rfl
  · exact (t.diff e.symm).elim
  · exact ⟨y,h,ha,hb,hc⟩
  · exact ⟨x,h.swap.turn,hb,ha,hc.symm⟩

lemma pendant_bound [Fintype V] [Fintype W] (ok : Supported G l H k S) (other : Frame H k S)
    (t : Trio G l S v a b c) :
    ∃ w i j, Trio H k S w a i j ∧ H.dist w (k a) ≤ G.dist v (l a) := by
  classical
  let T := Finset.univ.filter (fun v => ∃ i j, Trio G l S v a i j)
  have hv : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,c,t⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image T (fun w => G.dist w (l a)) ⟨v,hv⟩
  obtain ⟨x,y,h⟩ := (Finset.mem_filter.mp hu).2
  have lone : Alone G l S u a := by
    intro z hz rz az
    by_contra bad
    obtain ⟨w,hw,lt,_⟩ := branch_shift ok.frame h hz rz az bad
    exact lt.not_ge (hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,y,hw⟩))
  obtain ⟨i,j,s,eai,eaj,eij⟩ := witness_through ok h lone
  obtain ⟨w,r⟩ := frame_trio other s.ha s.hb s.hc s.diff s.turn.turn.diff.symm s.turn.diff
    eai.2.1 eaj.2.1
  have e1 := eai.2.2
  have e2 := eaj.2.2
  have e3 := eij.2.2
  rw [s.ab,r.ab] at e1
  rw [s.ac,r.ac] at e2
  rw [s.bc,r.bc] at e3
  have := hm v hv
  exact ⟨w,i,j,r,by omega⟩

end CuttableEncodingProof
