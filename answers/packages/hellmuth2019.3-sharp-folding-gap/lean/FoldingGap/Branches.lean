module

public import FoldingGap.BranchDefs
public import FoldingGap.Switching

@[expose] public section

namespace FoldingGap
open Relation

variable {V S : Type} {N : Graph V S} {x y z u v w a b c : V} {A D : V → V → Prop}

namespace Branch

theorem left (h : Branch D x y z) : ReflTransGen D x y := by
  obtain ⟨_,_,e,_,_,p,_⟩ := h
  exact p.head e

theorem right (h : Branch D x y z) : ReflTransGen D x z := by
  obtain ⟨_,_,_,e,_,_,p⟩ := h
  exact p.head e

theorem map_path (sub : ∀ i j, D i j → A i j) (p : ReflTransGen D x y) :
    ReflTransGen A x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (sub _ _ e)

theorem map (sub : ∀ i j, D i j → A i j) (h : Branch D x y z) :
    Branch A x y z := by
  obtain ⟨a,b,p,q,d,e,f⟩ := h
  exact ⟨a,b,sub _ _ p,sub _ _ q,d,map_path sub e,map_path sub f⟩

theorem split (p : ReflTransGen D x y) (q : ReflTransGen D x z)
    (left : ¬ ReflTransGen D y z) (right : ¬ ReflTransGen D z y) :
    ∃ w, ReflTransGen D x w ∧ Branch D w y z := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact (left q).elim
  | @head a b e path ih =>
    rcases q.cases_head with eq|⟨c,f,r⟩
    · exact (right (eq ▸ path.head e)).elim
    by_cases h : b = c
    · subst c
      obtain ⟨w,t,h⟩ := ih r
      exact ⟨w,t.head e,h⟩
    exact ⟨a,.refl,b,c,e,f,h,path,r⟩

def crop (A : V → V → Prop) (x : V) (P : V → Prop) (u v : V) :=
  A u v ∧ ReflTransGen A x u ∧ P v

theorem crop_path {P : V → Prop} (back : ∀ i j, A i j → P j → P i)
    (r : ReflTransGen A x u) (p : ReflTransGen A u v) (q : P v) :
    ReflTransGen (crop A x P) u v := by
  induction p with
  | refl => exact .refl
  | tail path e ih => exact (ih (back _ _ e q)).tail ⟨e,r.trans path,q⟩

theorem crop_branch {P : V → Prop} (back : ∀ i j, A i j → P j → P i)
    (r : ReflTransGen A x u) (p : Branch A u v w) (q : P v) (s : P w) :
    Branch (crop A x P) u v w := by
  have along (i j) (h : ReflTransGen A i j) (g : P j) : P i := by
    induction h with
    | refl => exact g
    | tail _ e ih => exact ih (back _ _ e g)
  obtain ⟨l,m,e,f,d,h,k⟩ := p
  exact ⟨l,m,⟨e,r,along _ _ h q⟩,⟨f,r,along _ _ k s⟩,d,
    crop_path back (r.tail e) h q,crop_path back (r.tail f) k s⟩

theorem prune {a b c : S} (ok : Multi N) (sw : Switching N A) (d : Three a b c)
    (upper : Branch A x y (N.leaf c)) (lower : Branch A y (N.leaf a) (N.leaf b)) :
    Subdivision N a b c := by
  let P (u : V) := ReflTransGen A u (N.leaf a) ∨
    ReflTransGen A u (N.leaf b) ∨ ReflTransGen A u (N.leaf c)
  have back (u v : V) (e : A u v) (h : P v) : P u :=
    h.imp (fun p => p.head e) (Or.imp (fun p => p.head e) (fun p => p.head e))
  have at_a : P (N.leaf a) := .inl .refl
  have at_b : P (N.leaf b) := .inr (.inl .refl)
  have at_c : P (N.leaf c) := .inr (.inr .refl)
  refine ⟨d,crop A x P,x,y,fun i j e => sw.use _ _ e.1,?_,
    crop_branch back .refl upper (.inl lower.left) at_c,
    crop_branch back upper.left lower at_a at_b,?_⟩
  · intro i j k e f
    have ne : k ≠ N.root := fun q => ok.no_parent i (q ▸ sw.use i k e.1)
    exact (sw.parent k ne).unique e.1 f.1
  · rintro i j ⟨e,h,g⟩
    have walk := h.tail e
    exact ⟨crop_path back .refl h (back i j e g),
      g.imp (fun p => crop_path back walk p at_a)
        (Or.imp (fun p => crop_path back walk p at_b) (fun p => crop_path back walk p at_c))⟩

end Branch
end FoldingGap
