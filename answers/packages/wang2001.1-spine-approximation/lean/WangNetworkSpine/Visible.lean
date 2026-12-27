module

public import WangNetworkSpine.Common
public import WangNetworkSpine.Lower

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {N : Network n m} {v w : Fin N.size}
  {J : Labels n} {T : Finset (Sites m)}


variable {f : Fin n → Fin N.size}


def demand (M : Matrix n m) (J : Labels n) (T : Finset (Sites m)) (x : Fin m) :=
  ∃ C ∈ T, x ∈ C ∧ ∃ y ∈ C, Witness M J x y

def Represents (N : Network n m) (M : Matrix n m) (J : Labels n) (T : Finset (Sites m))
    (f : Fin n → Fin N.size) :=
  ∀ i ∈ J, ∀ x, demand M J T x → (x ∈ N.state (f i) ↔ x ∈ M.row i)

lemma Witness.flip (h : Witness M J x y) : Witness M J y x := by
  obtain ⟨⟨i,t,a,b⟩,j,k⟩ := h
  exact ⟨⟨i,t,b,a⟩,k,j⟩

lemma Witness.mono (h : Witness M J x y) (e : J ⊆ A) : Witness M A x y := by
  obtain ⟨⟨i,t,a,b⟩,⟨j,g,c,d⟩,⟨k,l,u,z⟩⟩ := h
  exact ⟨⟨i,e t,a,b⟩,⟨j,e g,c,d⟩,⟨k,e l,u,z⟩⟩

lemma Witness.replace (h : Witness M J x y)
    (e : ∀ i ∈ J, ∃ j ∈ A, (x ∈ M.row j ↔ x ∈ M.row i) ∧ (y ∈ M.row j ↔ y ∈ M.row i)) :
    Witness M A x y := by
  obtain ⟨⟨i,t,a,b⟩,⟨j,g,c,d⟩,⟨k,l,u,z⟩⟩ := h
  obtain ⟨i',p,aa,bb⟩ := e _ t
  obtain ⟨j',q,cc,dd⟩ := e _ g
  obtain ⟨k',r,zz,uu⟩ := e _ l
  exact ⟨⟨i',p,aa.mpr a,bb.mpr b⟩,⟨j',q,cc.mpr c,mt dd.mp d⟩,⟨k',r,uu.mpr u,mt zz.mp z⟩⟩

lemma visible_univ (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts) :
    visible M univ C := by
  obtain ⟨x,t,y,u,⟨i,p⟩,g,h⟩ := pair_in hp hc
  obtain ⟨j,a,b⟩ := not_subset.mp g
  obtain ⟨k,d,e⟩ := not_subset.mp h
  have q := mem_inter.mp p
  exact ⟨x,t,y,u,⟨i,mem_univ _,support_iff.mp q.1,support_iff.mp q.2⟩,
    ⟨j,mem_univ _,support_iff.mp a,mt support_iff.mpr b⟩,
    ⟨k,mem_univ _,support_iff.mp d,mt support_iff.mpr e⟩⟩

lemma Represents.two (h : Represents N M J T f) (c : demand M J T x) :
    ∃ i ∈ J, ∃ j ∈ J, x ∈ N.state (f i) ∧ x ∈ N.state (f j) ∧ f i ≠ f j := by
  obtain ⟨C,k,a,y,b,r⟩ := c
  have d := fun i u => h i u y ⟨C,k,b,x,a,r.flip⟩
  obtain ⟨i,t,m,n⟩ := r.1
  obtain ⟨j,w,p,q⟩ := r.2.1
  have t' := fun i u => h i u x ⟨C,k,a,y,b,r⟩
  refine ⟨i,t,j,w,(t' i t).mpr m,(t' j w).mpr p,fun e => q ((d j w).mp ?_)⟩
  rw [← e]
  exact (d i t).mpr n

def without (J : Labels n) (f : Fin n → Fin N.size) (v : Fin N.size) :=
  J.filter (fun i => f i ≠ v)

lemma still_some (h : Represents N M J T f) (c : C ∈ T) (t : visible M J C)
    (v : Fin N.size) : ∃ i ∈ without J f v, i ∈ componentUnion M C := by
  obtain ⟨x,a,y,b,w⟩ := t
  have d : demand M J T x := ⟨C,c,a,y,b,w⟩
  obtain ⟨i,g,j,r,p,q,u⟩ := h.two d
  by_cases e : f i = v
  · exact ⟨j,mem_filter.mpr ⟨r,fun k => u (e.trans k.symm)⟩,
      union_iff.mpr ⟨x,a,(h j r _ d).mp q⟩⟩
  · exact ⟨i,mem_filter.mpr ⟨g,e⟩,union_iff.mpr ⟨x,a,(h i g _ d).mp p⟩⟩

lemma must_see (t : visible M J C) (e : ¬ visible M (without J f v) C) :
    ∃ i ∈ J, f i = v ∧ i ∈ componentUnion M C := by
  by_contra z
  have k (i) (d : i ∈ J) (x) (a : x ∈ C) (b : x ∈ M.row i) : i ∈ without J f v :=
    mem_filter.mpr ⟨d,fun q => z ⟨i,d,q,union_iff.mpr ⟨x,a,b⟩⟩⟩
  obtain ⟨x,a,y,b,⟨i,g,m,n⟩,⟨j,l,u,r⟩,⟨w,f,p,q⟩⟩ := t
  exact e ⟨x,a,y,b,⟨i,k i g x a m,m,n⟩,⟨j,k j l x a u,u,r⟩,⟨w,k w f y b p,p,q⟩⟩

lemma carry_earlier (h : Represents N M J T f) (c : C ∈ T) (d : D ∈ T)
    (u : visible M J C) (w : visible M J D)
    (e : ¬ visible M (without J f v) C)
    (s : componentUnion M C ⊆ fibre M D R) : visible M (without J f v) D := by
  obtain ⟨i,p,g,z⟩ := must_see u e
  obtain ⟨j,q,y⟩ := still_some h c u v
  obtain ⟨a,A,b,B,k⟩ := w
  have a' : demand M J T a := ⟨D,d,A,b,B,k⟩
  have b' : demand M J T b := ⟨D,d,B,a,A,k.flip⟩
  have t := (fibre_iff.mp (s y)).trans (fibre_iff.mp (s z)).symm
  refine ⟨a,A,b,B,k.replace ?_⟩
  intro l r
  by_cases x : f l = v
  · have bnd (x) (m : x ∈ D) (d : demand M J T x) (g' : f i = f l) :
        x ∈ M.row j ↔ x ∈ M.row l := by
      have t' := Finset.ext_iff.mp t x
      simp only [mem_inter,m,and_true] at t'
      rw [t', ← h i p x d, ← h l r x d, g']
    exact ⟨j,q,bnd _ A a' (g.trans x.symm),bnd _ B b' (g.trans x.symm)⟩
  · exact ⟨l,mem_filter.mpr ⟨r,x⟩,Iff.rfl,Iff.rfl⟩

lemma separated.sub {U : Finset (Sites m)} (t : separated M T) (a : U ⊆ T) :
    separated M U := fun _ c _ d => t _ (a c) _ (a d)

lemma loss_bound (h : Represents N M J T f) (s : separated M T)
    (w : ∀ C ∈ T, visible M J C) (v : Fin N.size) :
    T.card ≤ (T.filter (visible M (without J f v))).card + 1 := by
  by_cases e : ∀ C ∈ T, visible M (without J f v) C
  · rw [filter_eq_self.mpr e];omega
  push Not at e
  obtain ⟨C,c,d⟩ := e
  have a : T.erase C ⊆ T.filter (visible M (without J f v)) := by
    intro D t
    obtain ⟨m,n⟩ := mem_erase.mp t
    refine mem_filter.mpr ⟨n,?_⟩
    rcases s C c D n m.symm with ⟨R,j⟩|⟨R,j⟩
    · exact carry_earlier h c n (w _ c) (w _ n) d j
    · by_contra y
      exact d (carry_earlier h n c (w _ n) (w _ c) y j)
  have t := card_le_card a
  rw [card_erase_of_mem c] at t
  omega

lemma represents_restrict (h : Represents N M J T f) {U : Finset (Sites m)}
    (e : A ⊆ J) (t : U ⊆ T) : Represents N M A U f := by
  rintro i j x ⟨C,p,a,y,b,w⟩
  exact h i (e j) x ⟨C,t p,a,y,b,w.mono e⟩

end
end WangNetworkSpineChallenge
