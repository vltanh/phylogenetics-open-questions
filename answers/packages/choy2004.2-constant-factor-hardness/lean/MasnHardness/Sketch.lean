module

public import MasnHardness.Canonical
public import MasnHardness.Paths

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

lemma Lane.end_mem {p : List V} (h : Lane N u p v) : v ∈ u :: p := by
  induction p generalizing u with
  | nil => exact List.mem_singleton.mpr (show u = v from h).symm
  | cons x p ih => exact List.mem_cons_of_mem _ (ih h.2)

variable [DecidableEq α]

structure Sketch (N : Network V α) (A : Set V) (u : V) (t : Form α) where
  f : Form α → V
  p : Form α → List V
  entry : ∃ q, p t = u :: q ∧ Lane N u q (f t)
  ins : ∀ x ∈ t.nodes, ∀ z ∈ p x, z ∈ A ∧ Reach N u z
  mark : ∀ x ∈ t.nodes, ∀ b, x.head = some b → N.label (f x) = some b
  mem : ∀ x ∈ t.nodes, f x ∈ N.vertices ∧ f x ∈ p x
  arc : ∀ x ∈ t.nodes, ∀ y, Child x y → Lane N (f x) (p y) (f y)
  sep : ∀ x ∈ t.nodes, ∀ y ∈ t.nodes, ∀ z ∈ p x, z ∈ p y → x = y

lemma Sketch.away (S : Sketch N A v t) (e : Edge N u v) {x : Form α} (hx : x ∈ t.nodes) :
    u ∉ S.p x := by
  intro h
  exact N.acyclic _ (edge_reach_strict e (S.ins x hx u h).2)

def Sketch.tip (hu : u ∈ A) (h : N.label u = some a) : Sketch N A u (.leaf a) where
  f := fun _ => u
  p := fun _ => [u]
  entry := ⟨[],rfl,rfl⟩
  ins := by
    intro _ _ z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨hu,.refl⟩
  mark := by
    intro x hx b e
    obtain rfl := mem_singleton.mp hx
    exact h.trans (congrArg some (Option.some.inj e))
  mem := fun _ _ => ⟨lab_mem h,by simp⟩
  arc := by
    intro x hx y c
    obtain rfl := mem_singleton.mp hx
    cases c
  sep := fun _ hx _ hy _ _ _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

def Sketch.pass (hu : u ∈ A) (e : Edge N u v) (S : Sketch N A v t) :
    Sketch N A u t where
  f := S.f
  p := fun x => if x = t then u :: S.p x else S.p x
  entry := by
    obtain ⟨q,hq,g⟩ := S.entry
    exact ⟨S.p t,by simp,by rw [hq];exact ⟨e,g⟩⟩
  ins := by
    intro x hx z hz
    have K : z ∈ S.p x → z ∈ A ∧ Reach N u z :=
      fun m => ⟨(S.ins x hx z m).1,.head e (S.ins x hx z m).2⟩
    split at hz
    · rcases List.mem_cons.mp hz with rfl|q
      · exact ⟨hu,.refl⟩
      · exact K q
    · exact K hz
  mark := S.mark
  mem := by
    intro x hx
    obtain ⟨a,b⟩ := S.mem x hx
    refine ⟨a,?_⟩
    split
    · exact List.mem_cons_of_mem _ b
    · exact b
  arc := by
    intro x hx y c
    rw [ite_eq_right (root_out hx c)]
    exact S.arc x hx y c
  sep := by
    intro x hx y hy z zx zy
    by_cases g : z = u
    · subst z
      have h : x = t := by
        by_contra ne
        rw [ite_eq_right ne] at zx
        exact S.away e hx zx
      have k : y = t := by
        by_contra ne
        rw [ite_eq_right ne] at zy
        exact S.away e hy zy
      exact h.trans k.symm
    · exact S.sep x hx y hy z
        (by split at zx;exact (List.mem_cons.mp zx).resolve_left g;exact zx)
        (by split at zy;exact (List.mem_cons.mp zy).resolve_left g;exact zy)

def joined {Z : Type} (l r : Form α) (root : Z) (f g : Form α → Z) (x : Form α) :=
  if x ∈ l.nodes then f x else if x ∈ r.nodes then g x else root

lemma joined_left {Z : Type} {root : Z} {f g : Form α → Z} {x : Form α}
    (h : x ∈ l.nodes) : joined l r root f g x = f x := by simp [joined,h]

lemma joined_right {Z : Type} {root : Z} {f g : Form α → Z} {x : Form α}
    (d : Disjoint l.nodes r.nodes) (h : x ∈ r.nodes) : joined l r root f g x = g x := by
  simp [joined,h,show x ∉ l.nodes from fun z => disjoint_left.mp d z h]

lemma joined_top {Z : Type} {root : Z} {f g : Form α → Z} :
    joined l r root f g (.fork l r) = root := by
  simp [joined,Form.left_out,Form.right_out]

lemma Sketch.split_path (hu : u ∈ A) (e : Edge N u v) (g : Edge N u w)
    (i : B ⊆ A) (j : C ⊆ A)
    (x : Sketch N B v l) (y : Sketch N C w r)
    {z : V} (m : z ∈ joined l r [u] x.p y.p t) :
    z ∈ A ∧ Reach N u z := by
  unfold joined at m
  split at m
  next h =>
    have q := x.ins _ h _ m
    exact ⟨i q.1,.head e q.2⟩
  next =>
    split at m
    next h =>
      have q := y.ins _ h _ m
      exact ⟨j q.1,.head g q.2⟩
    next =>
      obtain rfl := List.mem_singleton.mp m
      exact ⟨hu,.refl⟩

def Sketch.fork (hu : u ∈ A) (e : Edge N u v) (g : Edge N u w)
    (i : B ⊆ A) (j : C ⊆ A) (dis : Disjoint B C)
    (d : Disjoint l.nodes r.nodes) (x : Sketch N B v l) (y : Sketch N C w r) :
    Sketch N A u (.fork l r) where
  f := joined l r u x.f y.f
  p := joined l r [u] x.p y.p
  entry := ⟨[],joined_top,by rw [joined_top];rfl⟩
  ins := fun _ _ _ m => split_path hu e g i j x y m
  mark := by
    intro t ht a h
    rw [Form.nodes,mem_insert,mem_union] at ht
    rcases ht with rfl|ht|ht
    · contradiction
    · rw [joined_left ht]
      exact x.mark _ ht _ h
    · rw [joined_right d ht]
      exact y.mark _ ht _ h
  mem := by
    intro t ht
    rw [Form.nodes,mem_insert,mem_union] at ht
    rcases ht with rfl|ht|ht
    · rw [joined_top,joined_top]
      exact ⟨edge_src e,by simp⟩
    · rw [joined_left ht,joined_left ht]
      exact x.mem _ ht
    · rw [joined_right d ht,joined_right d ht]
      exact y.mem _ ht
  arc := by
    intro t ht s c
    rw [Form.nodes,mem_insert,mem_union] at ht
    rcases ht with rfl|ht|ht
    · rw [joined_top]
      cases c with
      | left =>
        obtain ⟨q,m,h⟩ := x.entry
        rw [joined_left l.contains_self,joined_left l.contains_self,m]
        exact ⟨e,h⟩
      | right =>
        obtain ⟨q,m,h⟩ := y.entry
        rw [joined_right d r.contains_self,joined_right d r.contains_self,m]
        exact ⟨g,h⟩
    · have ms := Form.nodes_sub ht c.isNode
      rw [joined_left ht,joined_left ms,joined_left ms]
      exact x.arc _ ht _ c
    · have ms := Form.nodes_sub ht c.isNode
      rw [joined_right d ht,joined_right d ms,joined_right d ms]
      exact y.arc _ ht _ c
  sep := by
    intro t ht s hs z mt ms
    rw [Form.nodes,mem_insert,mem_union] at ht hs
    rcases ht with rfl|ht|ht <;> rcases hs with rfl|hs|hs
    · rfl
    · rw [joined_top,List.mem_singleton] at mt
      rw [joined_left hs,mt] at ms
      exact (x.away e hs ms).elim
    · rw [joined_top,List.mem_singleton] at mt
      rw [joined_right d hs,mt] at ms
      exact (y.away g hs ms).elim
    · rw [joined_top,List.mem_singleton] at ms
      rw [joined_left ht,ms] at mt
      exact (x.away e ht mt).elim
    · rw [joined_left ht] at mt
      rw [joined_left hs] at ms
      exact x.sep _ ht _ hs _ mt ms
    · rw [joined_left ht] at mt
      rw [joined_right d hs] at ms
      exact (Set.disjoint_left.mp dis (x.ins _ ht _ mt).1 (y.ins _ hs _ ms).1).elim
    · rw [joined_top,List.mem_singleton] at ms
      rw [joined_right d ht,ms] at mt
      exact (y.away g ht mt).elim
    · rw [joined_right d ht] at mt
      rw [joined_left hs] at ms
      exact (Set.disjoint_left.mp dis (x.ins _ hs _ ms).1 (y.ins _ ht _ mt).1).elim
    · rw [joined_right d ht] at mt
      rw [joined_right d hs] at ms
      exact y.sep _ ht _ hs _ mt ms

lemma Span.sketch (h : Span N A u t) : Nonempty (Sketch N A u t) := by
  induction h with
  | tip hu h => exact ⟨.tip hu h⟩
  | pass hu e _ ih => exact ⟨.pass hu e ih.some⟩
  | fork hu e g i j dis x y ih it =>
    have h := (Span.fork hu e g i j dis x y).sound
    exact ⟨.fork hu e g i j dis (Form.parts h.2.2) ih.some it.some⟩

end
end MasnHardnessChallenge
