module

public import TemporalTraversal.Duration

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma peelTwo (c : InTier A k (A :: B :: D :: r)) :
    ∃ e f es, Step e A B ∧ Step f B D ∧ Completed D es (D :: r) ∧
      ([e,f] ++ es).count .reticulation = k := by
  obtain ⟨_,c,rfl⟩ := c
  cases c with
  | cons h c =>
    cases c with
    | cons g u => exact ⟨_,_,_,h,g,u,rfl⟩

lemma firstDiamond (p : Private A) (x : InTier A k (A :: B :: D :: r))
    (y : InTier A k (A :: C :: D :: r)) (ne : B ≠ C) : FirstLink A k B C := by
  obtain ⟨e,f,es,h,i,v,q⟩ := peelTwo x
  obtain ⟨g,j,fs,l,m,w,z⟩ := peelTwo y
  have b := (Proof.step_private _ _ _ p h).1
  have d := (Proof.step_private _ _ _ b i).1
  have eq := v.unique w d
  subst fs
  refine ⟨ne,D,e,f,g,j,h,i,l,m,?_,_,_,v,q⟩
  rw [List.count_append] at q z
  omega

lemma project_one (p : Private A) (q : TierMove A k s r) (b : s[1]? = some B) :
    ∃ C, r[1]? = some C ∧ ReflTransGen (FirstLink A k) B C := by
  obtain ⟨x,y,l,t,u,v,hl,ht,n,rfl,rfl⟩ := q
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | cons c l =>
      simp at b
      exact ⟨B,by simp [b],.refl⟩
    | nil =>
      cases t with
      | nil => contradiction
      | cons d t =>
        obtain ⟨_,e⟩ := x.form
        have f : a = A := (List.cons.inj e).1
        subst a
        have eq : u = B := by simpa using b
        subst u
        exact ⟨v,rfl,.single (firstDiamond p (B:=B) (C:=v) (D:=d) (r:=t) x y n)⟩

lemma project_route (p : Private A) (q : Path A k n s r)
    (b : s[1]? = some B) (c : r[1]? = some C) :
    ReflTransGen (FirstLink A k) B C := by
  induction q generalizing B with
  | stay =>
    have h := Option.some.inj (b.symm.trans c);subst B; exact .refl
  | advance f _ ih =>
    obtain ⟨_,g,j⟩ := project_one p f b
    exact j.trans (ih g c)

namespace Proof

/-- Feasible first choices are connected by diamonds (`lem:first`). -/
theorem first_step_connected {X : Type} [DecidableEq X]
    (A B C : Family X) (k : ℕ) (hA : Private A)
    (hB : FirstChoice A k B) (hC : FirstChoice A k C) :
    Relation.ReflTransGen (FirstLink A k) B C := by
  obtain ⟨c,x,e⟩ := hB
  obtain ⟨d,y,f⟩ := hC
  exact project_route hA (quadratic_route A k c d hA x y) e f

end Proof
end TemporalTraversal
