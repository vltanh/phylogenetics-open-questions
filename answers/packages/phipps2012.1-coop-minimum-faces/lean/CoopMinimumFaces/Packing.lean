module

public import CoopMinimumFaces.SearchDefs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {m i j p a b c d lo hi s t : ℤ} {k l n : ℕ} {S R : Support}
  {D : Table} {h : ℤ → ℕ}


theorem Pack.bounds (P : Pack S p a b k) (ac : c ≤ a) (bd : b ≤ d) :
    Pack S p c d k := by
  cases P with
  | nil => exact .nil
  | cons u v w x e r => exact .cons (ac.trans_lt u) v w (x.trans_le bd) e r

theorem Pack.mono (P : Pack R p a b k) (rs : ∀ x y, R x y → S x y) :
    Pack S p a b k := by
  induction P with
  | nil => exact .nil
  | cons u v w x e _ ih => exact .cons u v w x (rs _ _ e) ih

theorem Pack.swap (rs : ∀ x y, R x y → S x y) (P : Pack S p a b k)
    (Q : Pack R j lo hi l) (al : a ≤ lo) (jp : j ≤ p) (pb : p < b) :
    Pack S j a b l ∨ ∃ c d, R c d ∧ lo < c ∧ c < p ∧ p < d ∧ d < hi ∧
      Pack S p c d k := by
  induction k generalizing a b lo hi l with
  | zero =>
    cases Q with
    | nil => exact .inl .nil
    | @cons _ _ c d _ u v w x e r =>
      by_cases db : d < b
      · exact .inl (.cons (by omega) v w db (rs _ _ e) (r.mono rs))
      exact .inr ⟨c,d,e,u,by omega,by omega,x,.nil⟩
  | succ k ih =>
    cases Q with
    | nil => exact .inl .nil
    | @cons _ _ c d _ u v w x e r =>
      by_cases db : d < b
      · exact .inl (.cons (by omega) v w db (rs _ _ e) (r.mono rs))
      cases P with
      | @cons _ _ z y _ az zp py yb zys small =>
        by_cases cz : c < z
        · exact .inr ⟨c,d,e,u,by omega,by omega,x,.cons cz zp py (by omega) zys small⟩
        rcases ih small r (by omega) py with left|⟨s,t,f,cs,sp,pt,td,T⟩
        · exact .inl (.cons az (by omega) (by omega) yb zys left)
        · exact .inr ⟨c,d,e,u,by omega,by omega,x,.cons cs sp pt td (rs _ _ f) T⟩

theorem Cap.top (H : Cap m S D h) (aS : S a b) (ap : a < p) (pb : p < b)
    (P : Pack S p a b k) : k + 1 ≤ h p := by
  obtain ⟨ua,_,bv,ha | hb⟩ := H.support aS
  · have ds := H.safe (i := 0) (j := p) (t := 0) (by omega) (by omega) (by omega)
      (by omega) .nil (.cons (by omega) ap pb (by omega) aS P)
    have le := H.left (i := p) (by omega) (by omega)
    omega
  · have ds := H.safe (i := p) (j := m) (t := m-1) (by omega) (by omega) (by omega)
      (by omega) (.cons (by omega) ap pb (by omega) aS P) .nil
    have le := H.right (i := p) (by omega) (by omega)
    omega

theorem Cap.exposed (H : Cap m S D h) (ab : Chosen S h a b) (cd : S c d)
    (ca : c < a) (bd : b < d) : False := by
  obtain ⟨e,p,k,u,v,r,w⟩ := ab
  have lt := H.top cd (by omega : c < p) (by omega) (.cons ca u v bd e r)
  omega

theorem Cap.overlap (H : Cap m S D h) (ab : Chosen S h a b) (cd : Chosen S h c d) :
    c ≤ b := by
  obtain ⟨e,i,k,u,v,r,w⟩ := ab
  obtain ⟨e',j,l,u',v',r',w'⟩ := cd
  obtain ⟨a₀,_,_,_⟩ := H.support e
  obtain ⟨_,_,dm,_⟩ := H.support e'
  by_contra! bc
  have f := H.safe (t := b) (i := i) (j := j) (by omega) (by omega) (by omega)
    (by omega) (.cons (by omega) u v (by omega) e r)
      (.cons bc u' v' (by omega) e' r')
  have g := H.through (i := i) (j := j) (by omega) (by omega) (by omega)
  omega

theorem Cap.spare (H : Cap m S D h) (P : Pack (Stay S h) p a b k)
    (u : 0 ≤ p) (v : p ≤ m) : k + 1 ≤ h p := by
  cases P with
  | nil => exact H.pos u v
  | @cons _ _ c d _ _ cp pd _ e r =>
    have sub : Pack S p c d _ := r.mono (fun _ _ e => e.1)
    have ds := H.top e.1 cp pd sub
    by_contra! bad
    exact e.2 ⟨e.1,p,_,cp,pd,sub,by omega⟩

theorem Cap.transfer (H : Cap m S D h) (ab : Chosen S h a b)
    (ia : i < a) (aj : a < j) (i₀ : 0 ≤ i) (jm : j ≤ m)
    (P : Pack S i (-1) a k) (Q : Pack (Stay S h) j a (m+1) l) :
    k + l + 2 ≤ D i j := by
  obtain ⟨e,p,r,ap,pb,Z,hp⟩ := ab
  obtain ⟨_,_,bm,_⟩ := H.support e
  by_cases jp : j ≤ p
  · rcases Z.swap (fun _ _ e => e.1) Q le_rfl jp pb with T | ⟨c,d,f,_,cp,pd,_,R'⟩
    · have hq := H.safe i₀ (show i ≤ a-1 by omega) (by omega) jm
        (P.bounds le_rfl (by omega)) (.cons (by omega) aj (by omega) (by omega) e T)
      omega
    · exact (f.2 ⟨f.1,p,r,cp,pd,R',hp⟩).elim
  · have ds := H.safe i₀ (show i ≤ a-1 by omega) (by omega) (show p ≤ m by omega)
      (P.bounds le_rfl (by omega)) (.cons (by omega) ap pb (by omega) e Z)
    have dt := H.spare Q (by omega) jm
    have cr := H.cross₁ i₀ (by omega : i < p) (by omega) jm
    omega

def Flip (S : Support) : Support := fun a b => S (-b) (-a)

theorem Pack.flip (P : Pack S p a b k) : Pack (Flip S) (-p) (-b) (-a) k := by
  induction P with
  | nil => exact .nil
  | @cons _ _ c d _ ac cp pd db e _ ih =>
    exact .cons (by omega) (by omega : -d < -p) (by omega : -p < -c) (by omega)
      (by simpa [Flip]) ih

theorem Pack.unflip (P : Pack (Flip S) (-p) a b k) : Pack S p (-b) (-a) k := by
  have eq : Flip (Flip S) = S := by funext x y; simp [Flip]
  simpa [eq] using P.flip

theorem Cap.transfer' (H : Cap m S D h) (ab : Chosen S h a b)
    (ib : i < b) (bj : b < j) (i₀ : 0 ≤ i) (jm : j ≤ m)
    (P : Pack (Stay S h) i (-1) b k) (Q : Pack S j b (m+1) l) :
    k + l + 2 ≤ D i j := by
  obtain ⟨e,p,r,ap,pb,Z,hp⟩ := ab
  obtain ⟨au,_,_,_⟩ := H.support e
  by_cases pi : p ≤ i
  · rcases Z.flip.swap (fun _ _ e => e.1) P.flip le_rfl (by omega) (by omega) with
      T | ⟨c,d,f,_,cp,pd,_,R'⟩
    · have t : Pack S i a b k := by simpa using T.unflip
      have hq := H.safe i₀ (show i ≤ b by omega) bj jm
        (.cons (by omega) (by omega) ib (by omega) e t) Q
      omega
    · exact (f.2 ⟨f.1,p,r,by omega,by omega,R'.unflip,hp⟩).elim
  · have ds := H.safe (show 0 ≤ p by omega) (show p ≤ b by omega) bj jm
      (.cons (by omega) ap pb (by omega) e Z) Q
    have dt := H.spare P i₀ (by omega)
    have cr := H.cross₂ i₀ (by omega : i < p) (by omega) jm
    omega

theorem Pack.stays (P : Pack (Expose m S h) p a b k) (bm : b ≤ m + 1) :
    Pack (Stay S h) p a b k := by
  induction P with
  | nil => exact .nil
  | cons ac cp pd db e _ ih =>
    rcases e with e|⟨_, eq⟩
    · exact .cons ac cp pd db e (ih (by omega))
    omega

theorem Cap.end_bound (H : Cap m S D h) (e : Expose m S h a b) : b ≤ m + 1 := by
  rcases e with ⟨e,_⟩|⟨_,e⟩
  · exact (H.support e).2.2.1.trans (by omega)
  exact e.le

theorem Cap.safe_exposed (H : Cap m S D h) : Safe (m+1) (Expose m S h) (Appended m D h) := by
  intro i j t k l i₀ it tj jm P Q
  have r := P.stays (by omega)
  have s := r.mono (S := S) (fun _ _ e => e.1)
  unfold Appended
  split
  · cases Q with
    | nil => exact H.spare r i₀ (by omega)
    | cons _ _ _ _ e _ =>
      have := H.end_bound e
      omega
  · cases Q with
    | nil => exact H.safe i₀ it tj (by omega) s .nil
    | @cons _ _ a b _ ta aj jb _ e Q =>
      have z := Q.stays (H.end_bound e)
      have q := z.mono (S := S) (fun _ _ e => e.1)
      rcases e with ⟨e,_⟩|⟨⟨d,ad|da⟩,eq⟩
      · have bm := (H.support e).2.2.1
        exact H.safe i₀ it tj (by omega) s (.cons ta aj jb (by omega) e q)
      · subst b
        exact H.transfer ad (by omega) aj i₀ (by omega) (s.bounds le_rfl (by omega)) z
      · subst b
        exact H.transfer' da (by omega) aj i₀ (by omega) (r.bounds le_rfl (by omega)) q

end Filling

end
end CoopMinimumFaces
