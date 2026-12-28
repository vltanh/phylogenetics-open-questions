module

public import CuttableEncoding.Cherry

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {l : X ↪ V} {k : X ↪ W} {S : Finset X} {v u : V} {w : W} {a b c x y z : X}

lemma pendant_lower (h : Alone G l S v a) (ra : G.Reachable v (l a))
    (t : Trio G l S u a x y) : G.dist v (l a) ≤ G.dist u (l a) := by
  have rx := ra.trans (t.ra.symm.trans t.rb)
  have ry := ra.trans (t.ra.symm.trans t.rc)
  have e1 := h x t.hb rx t.diff
  have e2 := h y t.hc ry t.turn.turn.diff.symm
  have e3 := rx.symm.dist_triangle_left (l y)
  rw [dist_comm (G := G) (u := l x) (v := v)] at e3
  rw [t.ab] at e1
  rw [t.ac] at e2
  rw [t.bc] at e3
  omega

lemma alone_of_lower [Fintype V] (f : Frame G l S) (t : Trio G l S v a b c)
    (h : ∀ u x y, Trio G l S u a x y → G.dist v (l a) ≤ G.dist u (l a)) :
    Alone G l S v a := by
  intro x hx rx ax
  by_contra bad
  obtain ⟨u,m,lt,_⟩ := branch_shift f t hx rx ax bad
  exact lt.not_ge (h u x c m)

lemma Fork.not_tip (m : Fork G v (l a) (l b) (l c)) (f : Frame G l S)
    (hx : x ∈ S) : v ≠ l x := by
  rintro rfl
  obtain ⟨i,hi⟩ := exists_toward m.ra m.va
  obtain ⟨j,hj⟩ := exists_toward m.rb m.vb
  exact dir_ne hi hj m.ab (f.tip x hx i j hi.1 hj.1)

lemma mirror_cherry [Fintype V] [Fintype W] (left : Supported G l H k S)
    (right : Supported H k G l S) (t : Trio G l S v a b c)
    (la : Alone G l S v a) (lb : Alone G l S v b) :
    ∃ w x, Trio H k S w a b x ∧ Alone H k S w a ∧ Alone H k S w b ∧
      G.dist v (l a) = H.dist w (k a) ∧ G.dist v (l b) = H.dist w (k b) ∧
      Seen G l H k a b ∧ Seen G l H k a x ∧ Seen G l H k b x := by
  obtain ⟨x,h,ab,ax,bx⟩ := cherry_seen left t la lb
  obtain ⟨w,m⟩ := frame_trio right.frame h.ha h.hb h.hc h.diff h.turn.turn.diff.symm
    h.turn.diff ab.2.1 ax.2.1
  have e1 := ab.2.2
  have e2 := ax.2.2
  have e3 := bx.2.2
  rw [h.ab,m.ab] at e1
  rw [h.ac,m.ac] at e2
  rw [h.bc,m.bc] at e3
  refine ⟨w,x,m,alone_of_lower right.frame m ?_,alone_of_lower right.frame m.swap ?_,
    by omega,by omega,ab,ax,bx⟩
  · intro r i j s
    obtain ⟨p,y,z,u,le⟩ := pendant_bound right left.frame s
    have := pendant_lower la t.ra u
    omega
  · intro r i j s
    obtain ⟨p,y,z,u,le⟩ := pendant_bound right left.frame s
    have := pendant_lower lb t.rb u
    omega

lemma exchange_reach (h : Trio G l S v a b c) (r : G.Reachable (l a) (l x)) :
    G.Reachable (l b) (l x) := h.rb.symm.trans (h.ra.trans r)

lemma exchange_seen (t : Trio G l S v a b c)
    (la : Alone G l S v a) (lb : Alone G l S v b) {d : X}
    (m : Trio H k S w a b d) (ka : Alone H k S w a) (kb : Alone H k S w b)
    (ea : G.dist v (l a) = H.dist w (k a)) (eb : G.dist v (l b) = H.dist w (k b))
    (hx : x ∈ S) (ax : a ≠ x) (bx : b ≠ x) (seen : Seen G l H k a x) :
    Seen G l H k b x := by
  have rx := t.ra.trans seen.1
  have sx := m.ra.trans seen.2.1
  have e := seen.2.2
  rw [la x hx rx ax,ka x hx sx ax] at e
  refine ⟨exchange_reach t seen.1,exchange_reach m seen.2.1,?_⟩
  rw [lb x hx rx bx,kb x hx sx bx]
  omega

lemma excludes_cherry [Fintype V] [DecidableEq X]
    (f : Frame G l S) (t : Trio G l S v a b c)
    (la : Alone G l S v a) (lb : Alone G l S v b) {i j d : X}
    (r : Trio G l (S.erase a) u i j d) (m : Trio G l S u a x y) :
    G.dist (l a) (l b) ≠ G.dist u (l a) + G.dist u (l b) := by
  intro eq
  have rb := m.ra.trans (t.ra.symm.trans t.rb)
  have ub := m.toFork.not_tip f t.hb
  have ex : ∃ z, Trio G l S u a b z := by
    by_cases h : G.dist (l x) (l b) = G.dist u (l x) + G.dist u (l b)
    · refine ⟨x,⟨m.ra,rb,m.rb,m.va,ub,m.vb,eq,m.ab,?_⟩,m.ha,t.hb,m.hb⟩
      rw [dist_comm,h,add_comm]
    · have hxy := fork_other f.acy m.rb m.rc rb m.vb m.vc m.bc h
      refine ⟨y,⟨m.ra,rb,m.rc,m.va,ub,m.vc,eq,m.ac,?_⟩,m.ha,t.hb,m.hc⟩
      rw [dist_comm,hxy,add_comm]
  obtain ⟨z,hz⟩ := ex
  have ea := pendant_lower la t.ra hz
  have eb := pendant_lower lb t.rb hz.swap
  have e := t.ab
  have ha := alone_of_lower f hz (fun _ _ _ tri => by
    have := pendant_lower la t.ra tri
    omega)
  have r' : Trio G l S u i j d := ⟨r.toFork,(Finset.mem_erase.mp r.ha).2,
    (Finset.mem_erase.mp r.hb).2,(Finset.mem_erase.mp r.hc).2⟩
  rcases ha.member m.ra m.va f r' with hi|hj|hd
  · exact (Finset.mem_erase.mp r.ha).1 hi.symm
  · exact (Finset.mem_erase.mp r.hb).1 hj.symm
  · exact (Finset.mem_erase.mp r.hc).1 hd.symm

lemma supported_erase [Fintype V] [DecidableEq X] (left : Supported G l H k S)
    (t : Trio G l S v a b c) (la : Alone G l S v a) (lb : Alone G l S v b) {d : X}
    (m : Trio H k S w a b d) (ka : Alone H k S w a) (kb : Alone H k S w b)
    (ea : G.dist v (l a) = H.dist w (k a)) (eb : G.dist v (l b) = H.dist w (k b))
    (bd : Seen G l H k b d) : Supported G l H k (S.erase a) := by
  have sub := Finset.erase_subset a S
  have exch := fun {x} => @exchange_seen V W X G H l k S v w a b c x t la lb d m ka kb ea eb
  refine ⟨⟨left.frame.acy,left.frame.small,fun _ h => left.frame.tip _ (sub h)⟩,?_,?_⟩
  · intro i hi j hj ij hr
    obtain ⟨x,hx,ix,s⟩ := left.pair i (sub hi) j (sub hj) ij hr
    by_cases xa : x = a
    · subst x
      by_cases ib : i = b
      · subst i
        exact ⟨d,Finset.mem_erase.mpr ⟨m.turn.turn.diff,m.hc⟩,m.turn.diff,bd⟩
      exact ⟨b,Finset.mem_erase.mpr ⟨t.diff.symm,t.hb⟩,ib,
        (exch (sub hi) ix.symm (Ne.symm ib) s.symm).symm⟩
    exact ⟨x,Finset.mem_erase.mpr ⟨xa,hx⟩,ix,s⟩
  · intro u i j z r
    have aux : ∀ x y, Trio G l S u a x y → Seen G l H k a x → Seen G l H k a y →
        Seen G l H k x y → ∃ i j t, Trio G l (S.erase a) u i j t ∧ Seen G l H k i j ∧
          Seen G l H k i t ∧ Seen G l H k j t := by
      intro x y h ax ay xy
      have ne := excludes_cherry left.frame t la lb r h
      have rbu := h.ra.trans (t.ra.symm.trans t.rb)
      have ub := h.toFork.not_tip left.frame t.hb
      have bx := fork_other left.frame.acy h.ra h.rb rbu h.va h.vb h.ab ne
      have by' := fork_other left.frame.acy h.ra h.rc rbu h.va h.vc h.ac ne
      have tri : Trio G l (S.erase a) u b x y :=
        ⟨⟨rbu,h.rb,h.rc,ub,h.vb,h.vc,by rw [dist_comm,bx,add_comm],by rw [dist_comm,by',add_comm],
          h.bc⟩,Finset.mem_erase.mpr ⟨t.diff.symm,t.hb⟩,Finset.mem_erase.mpr ⟨h.diff.symm,h.hb⟩,
          Finset.mem_erase.mpr ⟨h.turn.turn.diff,h.hc⟩⟩
      exact ⟨b,x,y,tri,exch h.hb h.diff tri.diff ax,
        exch h.hc h.turn.turn.diff.symm tri.turn.turn.diff.symm ay,xy⟩
    obtain ⟨x,y,p,h,xy,xp,yp⟩ := left.cover u i j z
      ⟨r.toFork,sub r.ha,sub r.hb,sub r.hc⟩
    by_cases ex : x = a
    · subst x
      exact aux y p h xy xp yp
    by_cases ey : y = a
    · subst y
      exact aux x p h.swap xy.symm yp xp
    by_cases ep : p = a
    · subst p
      exact aux x y h.turn.turn xp.symm yp.symm xy
    exact ⟨x,y,p,⟨h.toFork,Finset.mem_erase.mpr ⟨ex,h.ha⟩, Finset.mem_erase.mpr ⟨ey,h.hb⟩,
      Finset.mem_erase.mpr ⟨ep,h.hc⟩⟩,xy,xp,yp⟩

end CuttableEncodingProof
