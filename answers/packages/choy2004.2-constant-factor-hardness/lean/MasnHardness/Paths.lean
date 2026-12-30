module

public import MasnHardness.Span

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

def Lane (N : Network V α) (u : V) : List V → V → Prop
  | [], v => u = v
  | x::p, v => Edge N u x ∧ Lane N x p v

lemma Lane.reach {p : List V} (h : Lane N u p v) : Reach N u v := by
  induction p generalizing u with
  | nil => exact (show u = v from h) ▸ Relation.ReflTransGen.refl
  | cons x p ih => exact .head h.1 (ih h.2)

lemma Lane.last {p : List V} (h : Lane N u p v) : (u::p).getLast? = some v := by
  induction p generalizing u with
  | nil => simpa only [List.getLast?_singleton,Option.some.injEq] using (show u = v from h)
  | cons x p ih => exact ih h.2

lemma Lane.walk {p : List V} (h : Lane N u p v) : Walk (Edge N) (u::p) := by
  induction p generalizing u with
  | nil => simp [Walk]
  | cons x p ih =>
    have g := ih h.2
    simp only [Walk,List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.mem_cons] at *
    rintro e (rfl|t)
    · exact h.1
    · exact g e t

lemma lane_of {p : List V} (h : Walk (Edge N) (u::p)) (e : (u::p).getLast? = some v) :
    Lane N u p v := by
  induction p generalizing u with
  | nil => exact Option.some.inj e
  | cons x p ih =>
    refine ⟨h (u,x) (by simp),ih ?_ e⟩
    exact fun y hy => h y (List.mem_cons_of_mem _ hy)

lemma Lane.strict {p : List V} (h : Lane N u p v) (hw : w ∈ p) : Strict N u w := by
  induction p generalizing u with
  | nil => contradiction
  | cons x p ih =>
    rcases List.mem_cons.mp hw with rfl|hg
    · exact .single h.1
    · exact .head h.1 (ih h.2 hg)

lemma Lane.no_start {p : List V} (h : Lane N u p v) : u ∉ p :=
  fun h' => N.acyclic u (h.strict h')

lemma Lane.prepend {p : List V} (h : Lane N u p v)
    (g : Span N A v t) (hu : u ∈ A) (s : ∀ y ∈ p, y ∈ A) : Span N A u t := by
  induction p generalizing u with
  | nil =>
    have e : u = v := h
    exact e.symm ▸ g
  | cons x p ih =>
    exact .pass hu h.1 (ih h.2 (s x (by simp)) (fun y hy => s y (by simp [hy])))

variable {T : Network W α}

def belongs (T : Network W α) (f : W → V) (p : W × W → List V) (x : W) (z : V) :=
  z = f x ∨ ∃ a, Edge T a x ∧ z ∈ p (a,x)

structure Image (N : Network V α) (T : Network W α) where
  f : W → V
  p : W × W → List V
  onNodes : ∀ x ∈ T.vertices, f x ∈ N.vertices
  labels : ∀ x a, T.label x = some a → N.label (f x) = some a
  route : ∀ x y, Edge T x y → p (x,y) ≠ [] ∧ Lane N (f x) (p (x,y)) (f y)
  own : ∀ x ∈ T.vertices, ∀ y ∈ T.vertices, ∀ z, belongs T f p x z → belongs T f p y z → x = y

lemma tree_parent (ht : IsTree T) {x y z : W} (h : Edge T x z) (g : Edge T y z) : x = y := by
  have e := ht z (edge_dst h) (edge_not_root h)
  have hx : (x,z) ∈ incoming T.arcs z := mem_filter.mpr ⟨h,rfl⟩
  have hy : (y,z) ∈ incoming T.arcs z := mem_filter.mpr ⟨g,rfl⟩
  exact (Prod.mk.inj (card_le_one.mp e.le _ hx _ hy)).1

lemma Image.injective (D : Image N T) : Set.InjOn D.f (T.vertices : Set W) := by
  intro x hx y hy e
  exact D.own x hx y hy _ (.inl rfl) (.inl e)

lemma Image.showing {T : Network ℕ α} (D : Image N T) (ht : IsTree T) :
    Displays N T := by
  refine ⟨ht,D.f,fun e => D.f e.1 :: D.p e,D.onNodes,D.injective,D.labels,?_,?_⟩
  · rintro ⟨x,y⟩ e
    have h := (D.route x y e).2
    refine ⟨rfl,h.last,h.walk,?_⟩
    intro t ht m
    rcases List.mem_cons.mp m with z|z
    · exact Or.inl (D.injective ht (edge_src e) z)
    · exact Or.inr (D.own t ht y (edge_dst e) _ (.inl rfl) (.inr ⟨x,e,z⟩))
  · rintro ⟨i,j⟩ e ⟨k,l⟩ g ne z ht₁ ht₂
    rcases List.mem_cons.mp ht₁ with h|h <;> rcases List.mem_cons.mp ht₂ with h'|h'
    · exact ⟨i,Or.inl rfl,Or.inl (D.injective (edge_src e) (edge_src g) (h.symm.trans h')),h⟩
    · exact ⟨i,Or.inl rfl,Or.inr
        (D.own i (edge_src e) l (edge_dst g) z (.inl h) (.inr ⟨k,g,h'⟩)),h⟩
    · exact ⟨k,Or.inr
        (D.own k (edge_src g) j (edge_dst e) z (.inl h') (.inr ⟨i,e,h⟩)),Or.inl rfl,h'⟩
    · have m := D.own j (edge_dst e) l (edge_dst g) z (.inr ⟨i,e,h⟩) (.inr ⟨k,g,h'⟩)
      subst l
      exact (ne (Prod.ext (tree_parent ht e g) rfl)).elim

lemma of_display {U : Network ℕ α} (h : Displays N U) : Nonempty (Image N U) := by
  obtain ⟨_,f,q,mem,inj,lab,edges,hit⟩ := h
  let p := fun e => (q e).tail
  have eq : ∀ {i j}, Edge U i j → q (i,j) = f i :: p (i,j) := by
    intro i j e
    obtain ⟨s,h⟩ := List.head?_eq_some_iff.mp (edges _ e).1
    rw [h]
    simp [p,h]
  have route : ∀ i j, Edge U i j → p (i,j) ≠ [] ∧ Lane N (f i) (p (i,j)) (f j) := by
    intro i j e
    have m := (edges _ e).2
    rw [eq e] at m
    have l := lane_of m.2.1 m.1
    refine ⟨?_,l⟩
    intro h
    rw [h] at l
    exact edge_ne e (inj (edge_src e) (edge_dst e) l)
  have member : ∀ {i j z}, Edge U i j → z ∈ p (i,j) → z ∈ q (i,j) := by
    intro i j z e g
    rw [eq e]
    exact List.mem_cons_of_mem _ g
  have avoid : ∀ {i j x}, Edge U i j → x ∈ U.vertices → f x ∈ p (i,j) → x = j := by
    intro i j x e hx hu
    rcases (edges _ e).2.2.2 x hx (member e hu) with rfl|z
    · exact ((route _ _ e).2.no_start hu).elim
    · exact z
  refine ⟨⟨f,p,mem,lab,route,?_⟩⟩
  intro x hx y hy z zx zy
  rcases zx with rfl|⟨i,e,hi⟩
  · rcases zy with g|⟨j,g,hj⟩
    · exact inj hx hy g
    · exact avoid g hx hj
  rcases zy with rfl|⟨j,g,hj⟩
  · exact (avoid e hy hi).symm
  by_cases ne : (i,x) = (j,y)
  · exact (Prod.mk.inj ne).2
  obtain ⟨w,hxw,_,rfl⟩ := hit _ e _ g ne z (member e hi) (member g hj)
  have hw : w ∈ U.vertices := hxw.elim (fun h => h.symm ▸ edge_src e) (fun h => h.symm ▸ edge_dst e)
  exact (avoid e hw hi).symm.trans (avoid g hw hj)

end
end MasnHardnessChallenge
