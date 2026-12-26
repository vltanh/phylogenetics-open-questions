module
public import WernQuartets.RealizationDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Cherry
open SimpleGraph
open scoped Classical

lemma Cut.flip {V : Type} {G : SimpleGraph V} {x y z w : V}
    (c : Cut G x y z w) : Cut G y x z w := by
  obtain ⟨f,h,l,r,ne⟩ := c
  exact ⟨f,h,l.symm,r,l ▸ ne⟩

lemma Cut.swap {V : Type} {G : SimpleGraph V} {x y z w : V}
    (c : Cut G x y z w) : Cut G z w x y := by
  obtain ⟨f,h,l,r,ne⟩ := c
  exact ⟨f,h,r,l,ne.symm⟩

lemma Cut.singleton {V : Type} {G : SimpleGraph V} {x y z : V}
    (hx : (G.neighborSet x).ncard = 1) (ny : y ≠ x) (nz : z ≠ x) : Cut G x x y z := by
  obtain ⟨t,unique⟩ := Set.ncard_eq_one.mp hx
  let f (u : V) := decide (u = x)
  have endpoint {u : V} (e : G.Adj x u) : u = t := by
    have h : u ∈ G.neighborSet x := e
    rwa [unique,Set.mem_singleton_iff] at h
  have edge {u v : V} (e : G.Adj u v) (diff : f u ≠ f v) :
      (u = x ∧ v = t) ∨ (u = t ∧ v = x) := by
    by_cases a : u = x
    · subst u
      exact .inl ⟨rfl,endpoint e⟩
    by_cases b : v = x
    · subst v
      exact .inr ⟨endpoint e.symm,rfl⟩
    exact (diff (by simp [f,a,b])).elim
  refine ⟨f,?_,rfl,by simp [f,ny,nz],by simp [f,ny]⟩
  intro a b c d e g p q
  have i := edge e p
  have j := edge g q
  grind only

private lemma lift_boundary {V : Type} {G : SimpleGraph V} {f : V → Bool}
    (h : Boundary G f) (t : V) : Boundary (attach G t) (Sum.elim f fun _ => f t) := by
  let F := Sum.elim f (fun _ : Bool => f t)
  have old {x y : V ⊕ Bool} (e : (attach G t).Adj x y) (diff : F x ≠ F y) :
      ∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ G.Adj a b := by
    rcases x with x|x <;> rcases y with y|y
    · exact ⟨x,y,rfl,rfl,e⟩
    · exact (diff (congrArg f (show x = t from e))).elim
    · exact (diff (congrArg f (show t = y from Eq.symm e))).elim
    · exact (show False from e).elim
  intro x y z w e g p q
  obtain ⟨a,b,rfl,rfl,ab⟩ := old e p
  obtain ⟨c,d,rfl,rfl,cd⟩ := old g q
  rcases h a b c d ab cd p q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

lemma Cut.lift {α V : Type} {G : SimpleGraph V} {a b : α} (ne : a ≠ b)
    {l : {x : α // x ≠ a} ↪ V} {x y z w : α}
    (c : Cut G (l (collapse a b ne x)) (l (collapse a b ne y))
      (l (collapse a b ne z)) (l (collapse a b ne w))) :
    Cut (attach G (l ⟨b,ne.symm⟩)) (replaceTip a b l x) (replaceTip a b l y)
      (replaceTip a b l z) (replaceTip a b l w) := by
  obtain ⟨f,h,left,right,diff⟩ := c
  have eq (u : α) : Sum.elim f (fun _ : Bool => f (l ⟨b,ne.symm⟩)) (replaceTip a b l u) =
      f (l (collapse a b ne u)) := by
    by_cases e : u = a
    · simp [collapse,replaceTip,e]
    by_cases g : u = b
    · subst u
      simp [replaceTip,collapse,e]
    simp [replaceTip,collapse,e,g]
  refine ⟨_,lift_boundary h _,?_⟩
  simp only [eq]
  exact ⟨left,right,diff⟩

private lemma avoid_boundary {V : Type} {G : SimpleGraph V} {f : V → Bool}
    (h : Boundary G f) {x y : V} (edge : G.Adj x y) (diff : f x ≠ f y)
    {a b : V} (p : G.Walk a b) (avoid : x ∉ p.support) : f a = f b := by
  induction p with
  | nil => rfl
  | @cons a c b e p ih =>
    rw [Walk.support_cons,List.mem_cons,not_or] at avoid
    refine Eq.trans ?_ (ih avoid.2)
    by_contra d
    rcases h x y a c edge e diff d with h|h
    · exact avoid.1 h.1
    · exact avoid.2 (h.1.symm ▸ p.start_mem_support)

lemma Boundary.along {V : Type} {G : SimpleGraph V} {f : V → Bool} (h : Boundary G f)
    {a b v : V} (p : G.Walk a b) (simple : p.IsPath) (same : f a = f b)
    (mem : v ∈ p.support) : f v = f b := by
  induction p with
  | nil => simpa using congrArg f (show v = _ by simpa using mem)
  | @cons a c b e p ih =>
    have next : f c = f b := by
      by_contra ne
      have diff : f a ≠ f c := fun eq => ne (eq.symm.trans same)
      exact ne (avoid_boundary h e diff p (List.nodup_cons.mp simple.support_nodup).1)
    rcases List.mem_cons.mp mem with rfl|m
    · exact same
    · exact ih simple.of_cons next m

end WernQuartets.Cherry
