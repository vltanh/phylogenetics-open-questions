module

public import DiscoErrors.Reduce

@[expose] public noncomputable section

namespace DiscoErrors
open DiscoErrors.Tree
variable {A B : Type*} {f : B → A} {x y z w : Tree B} {t u v r : Tree A}
local notation "S" => speciesSet id

variable [DecidableEq A]

/-- The first argument points down an edge of the original rooted gene tree.
The other side consists of the sibling subtrees along its ancestor path. -/
inductive View (f : B → A) (t : Tree A) : Tree B → Tree B → Prop
  | base {u : Tree A} {x y : Tree B} :
      Full t u → Models f u (.node x y) → View f t x y
  | down {x y z : Tree B} :
      View f t (.node x y) z → View f t x (.node y z)
  | rev {x y z : Tree B} :
      View f t (.node x y) z → View f t x (.node z y)

lemma View.order (p : View f t x y) (h : Reorder x z) (k : Reorder y w) :
    View f t z w := by
  induction p generalizing z w with
  | base s b => exact .base s (b.order (.join h k))
  | down _ ih =>
    cases k with
    | join a b => exact .down (ih (.join h a) b)
    | swap a b => exact .rev (ih (.join h a) b)
  | rev _ ih =>
    cases k with
    | join a b => exact .rev (ih (.join h b) a)
    | swap a b => exact .down (ih (.join h b) a)

def Edge (f : B → A) (t : Tree A) (x y : Tree B) := View f t x y ∨ View f t y x

lemma Edge.order (p : Edge f t x y) (h : Reorder x z) (k : Reorder y w) :
    Edge f t z w := p.imp (fun q => q.order h k) (fun q => q.order k h)

lemma Edge.flip (p : Edge f t x y) : Edge f t y x := Or.symm p

lemma Edge.forward (p : Edge f t (node x y) z) : Edge f t x (node y z) := by
  rcases p with l|r
  · exact .inl (.down l)
  cases r with
  | base s m => exact .inl (.down (.base s (m.order (.swap (.rfl _) (.rfl _)))))
  | down v => exact .inl (.rev (v.order (.swap (.rfl _) (.rfl _)) (.rfl _)))
  | rev v => exact .inr (v.order (.swap (.rfl _) (.rfl _)) (.rfl _))

lemma Edge.backward (p : Edge f t x (node y z)) : Edge f t (node x y) z :=
  ((p.flip.order (.swap (.rfl _) (.rfl _)) (.rfl _)).forward.flip).order
    (.swap (.rfl _) (.rfl _)) (.rfl _)

def Positioned (f : B → A) (t : Tree A) : Tree B → Prop
  | leaf b => Full t (leaf (f b))
  | node l r => Edge f t l r

lemma Positioned.move (p : Positioned f t x) (s : RootStep x y) : Positioned f t y := by
  cases s with
  | order h =>
    cases h with
    | leaf => exact p
    | join a b => exact Edge.order p a b
    | swap a b => exact (Edge.order p a b).flip
  | leftToRight => exact Edge.forward p
  | rightToLeft => exact Edge.backward p

lemma positioned (nd : (leaves t).Nodup) (g : NoLoss f t x)
    (path : Relation.ReflTransGen RootStep x y) : Positioned f t y := by
  have h : Full t t := ⟨⟨nd,Finset.Subset.refl _,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩,rfl⟩
  induction path with
  | refl =>
    cases x with
    | leaf b => cases g; exact h
    | node l r => exact Or.inl (View.base h g.models)
  | tail _ s ih => exact ih.move s

/-- The accumulated side is either complete or exactly the complementary side
of a species edge incident with the downward copy. -/
def Invariant (f : B → A) (t : Tree A) (x z : Tree B) : Prop :=
  ∃ u, Good t u ∧ Models f u x ∧
    (Complete f t z ∨ ∃ v, Full t (node u v) ∧ Reduced f t v z)

lemma Invariant.advance (p : Invariant f t (node x y) z) (o : Together y z w) :
    Invariant f t x w := by
  obtain ⟨u,g,m,h⟩ := p
  cases m with
  | dup a b =>
    refine ⟨u,g,a,.inl ?_⟩
    rcases h with s | ⟨v,full,k⟩
    · exact s.add (b.reduce g) g o
    · exact ⟨_,full,(b.reduce g).combine k full.toGood o⟩
  | spec d a b =>
    have g' := g.order d.symm
    refine ⟨_,g'.left,a,?_⟩
    rcases h with s | ⟨v,full,k⟩
    · exact .inl (s.add (b.reduce g'.right) g'.right o)
    · have full' := (full.order (.join d.symm (.rfl _))).rotate
      exact .inr ⟨_,full',(b.reduce g'.right).combine k full'.toGood.right o⟩

lemma View.invariant (p : View f t x z) : Invariant f t x z := by
  induction p with
  | base g m =>
    cases m with
    | dup l r => exact ⟨_,g.toGood,l,.inl ⟨_,g,r.reduce g.toGood⟩⟩
    | spec h l r =>
      have e := g.order h.symm
      exact ⟨_,e.toGood.left,l,.inr ⟨_,e,r.reduce e.toGood.right⟩⟩
  | down _ ih => exact ih.advance (.inl rfl)
  | rev _ ih => exact ih.advance (.inr rfl)

lemma View.complete (p : View f t x y) (o : Together x y z) : Complete f t z := by
  obtain ⟨u,g,m,h⟩ := p.invariant
  rcases h with s | ⟨v,full,k⟩
  · exact s.add (m.reduce g) g o
  · exact ⟨_,full,(m.reduce g).combine k full.toGood o⟩

lemma Positioned.complete (p : Positioned f t x) : Complete f t x := by
  cases x with
  | leaf b => exact ⟨_,p,(Models.copy b).reduce (Full.toGood p)⟩
  | node l r =>
    change Edge _ _ _ _ at p
    exact p.elim (fun h => h.complete (.inl rfl)) (fun h => h.complete (.inr rfl))

end DiscoErrors
