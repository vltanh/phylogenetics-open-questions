module

public import ReticulateTargets.Charts

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y Z W U V K : Network} {x y z : ℕ} {S I J O L : List Pair}
    {m n l : ℕ}

open Kind Turn

lemma Two.large (d : Two B T x y) (n : x ≠ y) : T.arcs ≠ ∅ := by
  intro e
  exact n ((empty_root e d.2.1).symm.trans (empty_root e d.2.2))

namespace Triple
variable (d : Triple B x X y Y z Z) (p : Table B x y z)
    (a : Portfolio X m) (b : Portfolio Y n) (c : Portfolio Z l)

include d p a b c in
lemma plan : Plan (triple B x X y Y z Z) true (Fin (GridValue m n l)) := by
  obtain ⟨A,t,f,hq,all,row,col,reg⟩ := grid_draw a.pos b.pos c.pos
  apply Plan.reindex (A := A) _ (Fintype.equivFinOfCardEq hq)
  obtain ⟨w,mw,rw⟩ := a.plan
  obtain ⟨h,mh,rh⟩ := b.plan
  obtain ⟨g,mg,rg⟩ := c.plan
  obtain ⟨o,mo,ro⟩ := p.plan
  let regularAt (i : Fin m) (k : Fin l) := ∃ u j, f u = ⟨i,j,k,regular⟩
  let active (k : Fin l) := ∃ i, regularAt i k
  let side i k := if regularAt i k ∨ ¬active k then leftH else leftA
  let far k := if active k then rightB else rightH
  let turn (a : Cell m n l) :=
    match a.kind with
    | regular => plain
    | left => side a.i a.k
    | right => far a.k
  choose r mr kr using fun u =>
    d.build (mo (turn (f u))) (mw (f u).i) (mh (f u).j) (mg (f u).k)
  refine ⟨r,mr,?_⟩
  intro M hm
  obtain ⟨T,U,V,K,dt,du,dv,dk,rfl⟩ := d.include_cases hm
  obtain ⟨i,qi⟩ := rw _ du
  obtain ⟨j,qj⟩ := rh _ dv
  obtain ⟨k,qk⟩ := rg _ dk
  have hit {i' j' k' kind} {u : A} (eq : f u = ⟨i',j',k',kind⟩)
      (rr : Reduced B T (o (turn ⟨i',j',k',kind⟩)) true) (fi : x ∈ T.leaves → i' = i)
      (fj : y ∈ T.leaves → j' = j) (fk : z ∈ T.leaves → k' = k) :
      ∃ u, Reduced (triple B x X y Y z Z) (include3 T x U y V z K) (r u) true := by
    refine ⟨u,kr u _ _ _ _ dt du dv dk ?_ ?_ ?_ ?_⟩
    · rw [eq];exact rr
    · intro e;simpa only [eq,fi e] using qi
    · intro e;simpa only [eq,fj e] using qj
    intro e;simpa only [eq,fk e] using qk
  have regAct {u i j k} (e : f u = ⟨i,j,k,regular⟩) : active k := ⟨i,u,j,e⟩
  have noReg (n : ¬active k) :
      (∃ u, f u = ⟨i,j,k,left⟩) ∧ ∃ u, f u = ⟨i,j,k,right⟩ :=
    (all i j k).resolve_left fun ⟨_,e⟩ => n (regAct e)
  rcases ro T dt with ⟨nz,rr⟩|⟨nz,nx,rb⟩|⟨nx,ny,lh⟩|⟨ny,la,lh⟩|⟨nx,rb,rh⟩|
    ⟨ny,la,rr,rh⟩|⟨nx,rb,lh⟩|⟨rr,choice⟩
  · obtain ⟨_,_,eq⟩ := reg i j
    exact hit eq rr (fun _ => rfl) (fun _ => rfl) (fun e => (nz e).elim)
  · obtain ⟨_,k',eq⟩ := reg i j
    obtain ⟨_,_,e⟩ := col j k'
    exact hit e (by simpa [turn,far,regAct eq] using rb)
      (fun q => (nx q).elim) (fun _ => rfl) (fun q => (nz q).elim)
  · have ex : ∃ i, regularAt i k ∨ ¬active k := by
      by_cases f : active k
      · obtain ⟨v,p⟩ := f
        exact ⟨v,Or.inl p⟩
      exact ⟨i,Or.inr f⟩
    obtain ⟨i',ri⟩ := ex
    obtain ⟨_,_,e⟩ := row i' k
    exact hit e (by simpa only [turn,side,ite_eq_left ri] using lh)
      (fun q => (nx q).elim) (fun q => (ny q).elim) (fun _ => rfl)
  · obtain ⟨_,_,e⟩ := row i k
    refine hit e ?_ (fun _ => rfl) (fun q => (ny q).elim) (fun _ => rfl)
    dsimp [turn,side]
    split <;> assumption
  · obtain ⟨_,_,e⟩ := col j k
    refine hit e ?_ (fun q => (nx q).elim) (fun _ => rfl) (fun _ => rfl)
    dsimp [turn,far]
    split <;> assumption
  · by_cases on : active k
    · by_cases f : regularAt i k
      · obtain ⟨_,_,e⟩ := f
        exact hit e rr (fun _ => rfl) (fun q => (ny q).elim) (fun _ => rfl)
      obtain ⟨_,_,e⟩ := row i k
      exact hit e (by simpa [turn,side,on,f] using la) (fun _ => rfl)
        (fun q => (ny q).elim) (fun _ => rfl)
    obtain ⟨_,e⟩ := (noReg on).2
    exact hit e (by simpa [turn,far,on] using rh) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · by_cases on : active k
    · obtain ⟨_,_,e⟩ := col j k
      exact hit e (by simpa [turn,far,on] using rb) (fun q => (nx q).elim)
        (fun _ => rfl) (fun _ => rfl)
    obtain ⟨_,e⟩ := (noReg on).1
    exact hit e (by simpa [turn,side,on] using lh) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rcases all i j k with ⟨_,eq⟩|⟨⟨_,eu⟩,⟨_,ev⟩⟩
  · exact hit eq rr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rcases choice with ⟨u,v⟩|⟨u,v⟩
  · refine hit eu ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    dsimp [turn,side]
    split <;> assumption
  refine hit ev ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  dsimp [turn,far]
  split <;> assumption

include d a b c in
lemma pack {A : Type} (f : A → Fin m) (g : A → Fin n) (h : A → Fin l) (t : A → Network)
    (test : ∀ i, B.Display (t i) ∧ (t i).arcs ≠ ∅)
    (separate : ∀ O, MinimalReduction B O → ∀ i j,
      Reduced B (t i) O false → Reduced B (t j) O false →
      (x ∈ (t i).leaves → x ∈ (t j).leaves → f i = f j) →
      (y ∈ (t i).leaves → y ∈ (t j).leaves → g i = g j) →
      (z ∈ (t i).leaves → z ∈ (t j).leaves → h i = h j) → i = j) :
    Pack (triple B x X y Y z Z) false A := by
  obtain ⟨u,du,ru⟩ := a.pack
  obtain ⟨v,dv,rv⟩ := b.pack
  obtain ⟨k,dk,rk⟩ := c.pack
  refine ⟨fun i => include3 (t i) x (u (f i)) y (v (g i)) z (k (h i)),
    fun i => d.include_display (test i).1 (du _) (dv _) (dk _),?_⟩
  intro S m i j ri rj
  obtain ⟨O,_,_,_,o,mu,mv,mk,q⟩ := d.decode m
  obtain ⟨ti,xi,yi,zi⟩ := q _ _ _ _ (test i).1 (du _) (dv _) (dk _) (test i).2 ri
  obtain ⟨tj,xj,yj,zj⟩ := q _ _ _ _ (test j).1 (du _) (dv _) (dk _) (test j).2 rj
  exact separate O o i j ti tj (fun e f => ru _ mu _ _ (xi e) (xj f))
    (fun e f => rv _ mv _ _ (yi e) (yj f)) (fun e f => rk _ mk _ _ (zi e) (zj f))

end Triple

end
end ReticulateTargets
