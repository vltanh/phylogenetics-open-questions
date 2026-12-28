module
public import RankedDistance.Whole
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {I J : Ranks n} {Z V : Chain n} {d e : Tally n} {i : Fin n}

structure seam (I J : Ranks n) (a : Fin n) : Prop where
  left : a ∈ I
  right : a ∈ J
  only : ∀ i ∈ I, i ∈ J → i = a
  cover : ∀ i ∈ I ∪ J, ∀ j ∈ I ∪ J, j.val = i.val+1 → (i ∈ I ∧ j ∈ I) ∨ (i ∈ J ∧ j ∈ J)

theorem seam.symm (s : seam I J a) : seam J I a := by
  refine ⟨s.right,s.left,fun _ j i => s.only _ i j,?_⟩
  rw [union_comm]
  exact fun _ p _ q e => (s.cover _ p _ q e).symm

theorem seam.join (s : seam I J a) (p : localPath I X) (q : localPath J X) :
    localPath (I ∪ J) X := by
  intro i l j r g
  rcases s.cover _ l _ r g with m|m
  · exact p i m.1 j m.2 g
  exact q i m.1 j m.2 g

def woven (I J : Ranks n) (X Y : Chain n) (d e : Tally n) :=
  ∃ f, Route (I ∪ J) X f Y ∧ (∀ i ∈ I, f i = d i) ∧ (∀ i ∈ J, f i = e i)

theorem woven.symm (h : woven I J X Y d e) : woven J I X Y e d := by
  obtain ⟨f,w,t,u⟩ := h
  rw [union_comm] at w
  exact ⟨f,w,u,t⟩

theorem changed.back (m : changed I Z Y i) :
    matchesOn I Z (Function.update Y i (Z i)) := by
  intro j t
  by_cases e : j = i
  · simp [e]
  simp [e,m.2.2 j t e]

theorem changed.other (_m : changed I Z Y i) (h : i ∉ J) :
    matchesOn J Y (Function.update Y i (Z i)) := by
  intro j t
  have g : j ≠ i := fun e => h (e ▸ t)
  simp [g]

theorem changed.undo (m : changed I Z Y i) (J : Ranks n) :
    changed (I ∪ J) (Function.update Y i (Z i)) Y i := by
  refine ⟨mem_union_left _ m.1,by simpa using m.2.1,fun j _ e => ?_⟩
  simp [e]

theorem weave_internal (s : seam I J a) (p : Route I X d Z) (m : changed I Z Y i)
    (u : localPath I Y) (q : Route J X e Y) (l : i ≠ a)
    (ih : ∀ W, Route I X d W → Route J X e W → woven I J X W d e) :
    woven I J X Y (d + unitAt i) e := by
  have t : i ∉ J := fun h => l (s.only _ m.1 h)
  obtain ⟨f,v,b,c⟩ := ih _ (p.changeEnd m.back) (q.changeEnd (m.other t))
  refine ⟨_,v.snoc (m.undo J) (s.join u q.last),?_,?_⟩
  · intro j r
    simp [b j r]
  intro j r
  simp [c j r,unitAt,show j ≠ i from fun z => t (z ▸ r)]

theorem seam.weave (s : seam I J a)
    (p : Route I X d Y) (q : Route J X e Y) (h : d a ≤ 1) (k : e a ≤ 1) :
    woven I J X Y d e := by
  suffices ∀ l : ℕ, ∀ Y : Chain n, ∀ d e : Tally n, Route I X d Y → Route J X e Y →
      d a ≤ 1 → e a ≤ 1 → (∑ i ∈ I, d i) + (∑ i ∈ J, e i) ≤ l → woven I J X Y d e from
    this _ Y d e p q h k le_rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro Y d e r t u v b
    have count : d a = e a := (r.tight s.left u).symm.trans (t.tight s.right v)
    by_cases left : ∃ i, i ≠ a ∧ ∃ Z f, Route I X f Z ∧ changed I Z Y i ∧ d = f + unitAt i
    · obtain ⟨i,l',Z,f,w,m,rfl⟩ := left
      rw [tally_succ f m.1] at b
      have c : f a ≤ 1 := by simp only [Pi.add_apply] at u;omega
      apply weave_internal s w m r.last t l'
      intro V z g
      exact ih (l-1) (by omega) V _ _ z g c v (by omega)
    by_cases right : ∃ i, i ≠ a ∧ ∃ Z f, Route J X f Z ∧ changed J Z Y i ∧ e = f + unitAt i
    · obtain ⟨i,l',Z,f,w,m,rfl⟩ := right
      rw [tally_succ f m.1] at b
      have c : f a ≤ 1 := by simp only [Pi.add_apply] at v;omega
      apply woven.symm
      apply weave_internal s.symm w m t.last r l'
      intro V z g
      exact (ih (l-1) (by omega) V _ _ g z u c (by omega)).symm
    cases r with
    | nil y m =>
      cases t with
      | nil z g =>
        exact ⟨0,.nil (s.join y z) (fun _ j => (mem_union.mp j).elim (m _) (g _)),
          fun _ _ => rfl,fun _ _ => rfl⟩
      | @snoc f V _ i w o _ =>
        have := show i = a by by_contra z;exact right ⟨_,z,V,f,w,o,rfl⟩
        subst i
        simp [unitAt] at count
    | @snoc f V _ i w m y =>
      have := show i = a by by_contra z;exact left ⟨_,z,V,f,w,m,rfl⟩
      subst i
      cases t with
      | nil => simp [unitAt] at count
      | @snoc g W _ j x o z =>
        have := show j = a by by_contra q;exact right ⟨_,q,W,g,x,o,rfl⟩
        subst j
        rw [tally_succ f s.left,tally_succ g s.right] at b
        simp [unitAt] at u v
        have a0 := w.zero s.left u
        have b0 := x.zero s.right v
        have e0 : V a = W a := a0.symm.trans b0
        have y1 := w.changeEnd m.back
        have y2 := x.changeEnd o.back
        rw [← e0] at y2
        obtain ⟨p',d',q',r'⟩ := ih (l-1) (by omega) _ _ _ y1 y2 (by omega) (by omega) (by omega)
        refine ⟨_,d'.snoc (m.undo J) (s.join y z),?_,?_⟩
        · intro j h'
          simp [q' j h']
        intro j h'
        simp [r' j h']

end RankedDistance
