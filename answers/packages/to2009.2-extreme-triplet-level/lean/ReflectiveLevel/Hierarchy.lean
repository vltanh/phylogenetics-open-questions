module

public import ReflectiveLevel.Cost

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {H : Hierarchy X} {A B C : Finset X} {i j l : Fin (H.arity A)}

lemma sn_univ [Fintype X] (T : Profile X) : SNSet T univ :=
  fun _ _ _ _ _ c => (c (mem_univ _)).elim

lemma sn_one (wf : WellFormed T) (i : X) : SNSet T {i} := by
  intro a b c p q _
  rw [mem_singleton.mp p,mem_singleton.mp q]
  exact ⟨fun h => (wf.2 _ _ _ h).2.1 rfl,fun h => (wf.2 _ _ _ h).2.1 rfl⟩

lemma SNSet.laminar (dense : Dense T) (h : SNSet T A) (t : SNSet T B)
    {z} (za : z ∈ A) (zb : z ∈ B) : A ⊆ B ∨ B ⊆ A := by
  by_contra no
  obtain ⟨x,xa,xb⟩ := not_subset.mp (fun p => no (.inl p))
  obtain ⟨y,yb,ya⟩ := not_subset.mp (fun p => no (.inr p))
  have dt : DistinctTriple z x y :=
    ⟨fun e => xb (e ▸ zb),fun e => ya (e ▸ za),fun e => ya (e ▸ xa)⟩
  rcases dense _ _ _ dt with e|e|e
  · exact (t _ _ _ zb yb xb).1 e
  · exact (h _ _ _ za xa ya).1 e
  exact (h _ _ _ za xa ya).2 e

lemma ProperChild.eq (dense : Dense T) (p : ProperChild T A B) (q : ProperChild T A C)
    {z} (zb : z ∈ B) (zc : z ∈ C) : B = C := by
  rcases SNSet.laminar dense p.2.2.1 q.2.2.1 zb zc with s|s
  · exact Subset.antisymm s (by_contra fun n => p.2.2.2 C ⟨s,n⟩ q.2.1 q.2.2.1)
  exact Subset.antisymm (by_contra fun n => q.2.2.2 B ⟨s,n⟩ p.2.1 p.2.2.1) s

lemma proper_cover (wf : WellFormed T) (big : 2 ≤ A.card) {z} (za : z ∈ A) :
    ∃ B, ProperChild T A B ∧ z ∈ B := by
  classical
  let P (B : Finset X) := z ∈ B ∧ B ⊂ A ∧ SNSet T B
  have ne : (A.powerset.filter P).Nonempty := by
    have lt : ({z} : Finset X) ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr za,?_⟩
      intro eq
      rw [← eq,card_singleton] at big
      omega
    exact ⟨{z},mem_filter.mpr ⟨mem_powerset.mpr lt.1,mem_singleton_self z,lt,sn_one wf z⟩⟩
  obtain ⟨B,b,m⟩ := exists_max_image _ card ne
  obtain ⟨zb,s,h⟩ := (mem_filter.mp b).2
  refine ⟨B,⟨⟨z,zb⟩,s,h,?_⟩,zb⟩
  intro C bc ca t
  exact (card_lt_card bc).not_ge (m C
    (mem_filter.mpr ⟨mem_powerset.mpr ca.1,bc.1 zb,ca,t⟩))

lemma hierarchy_exists (T : Profile X) : ∃ H, ValidHierarchy T H := by
  classical
  let children (A : Finset X) := A.powerset.filter (ProperChild T A)
  let e (A) := (Fintype.equivFin ↥(children A)).symm
  let H : Hierarchy X := ⟨fun A => Fintype.card ↥(children A),fun A i => (e A i).val⟩
  refine ⟨H,fun A _ _ => ⟨fun _ _ p => (e A).injective (Subtype.ext p),?_⟩⟩
  intro C
  constructor
  · intro p
    let q : ↥(children A) := ⟨C,mem_filter.mpr ⟨mem_powerset.mpr p.2.1.1,p⟩⟩
    exact ⟨(e A).symm q,by simp [H,q]⟩
  rintro ⟨i,rfl⟩
  exact (mem_filter.mp (e A i).property).2

structure Node (T : Profile X) (H : Hierarchy X) (A : Finset X) : Prop where
  wf : WellFormed T
  dense : Dense T
  valid : ValidHierarchy T H
  sn : SNSet T A
  big : 2 ≤ A.card

namespace Node

variable (n : Node T H A)

include n

lemma child (i) : ProperChild T A (H.child A i) :=
  ((n.valid _ n.sn n.big).2 _).mpr ⟨i,rfl⟩

lemma cover {x} (xa : x ∈ A) : ∃ i, x ∈ H.child A i := by
  obtain ⟨B,h,b⟩ := proper_cover n.wf n.big xa
  obtain ⟨i,rfl⟩ := ((n.valid _ n.sn n.big).2 B).mp h
  exact ⟨i,b⟩

lemma unique {x} (xi : x ∈ H.child A i) (xj : x ∈ H.child A j) : i = j :=
  (n.valid _ n.sn n.big).1 (ProperChild.eq n.dense (n.child i) (n.child j) xi xj)

lemma nonempty : Nonempty (Fin (H.arity A)) := by
  obtain ⟨x,xa⟩ := card_pos.mp ((by decide : 0 < 2).trans_le n.big)
  exact (n.cover xa).elim fun i _ => ⟨i⟩

noncomputable def rep (i : Fin (H.arity A)) := Classical.choose (n.child i).1

lemma mem (i) : n.rep i ∈ H.child A i := Classical.choose_spec (n.child i).1

lemma injective : Function.Injective n.rep :=
  fun i j e => n.unique (n.mem i) (e.symm ▸ n.mem j)

lemma quotient_eq (uniform : UniformQuotients T H) :
    Quotient T H A = Pull T n.rep := by
  funext i j l
  apply propext
  constructor
  · intro t
    exact (uniform A n.sn n.big _ _ _ t.1 _ (n.mem i) _ (n.mem j) _ (n.mem l)).mp t
  intro h
  have dt := n.wf.2 _ _ _ h
  exact ⟨⟨fun e => dt.1 (congrArg n.rep e),fun e => dt.2.1 (congrArg n.rep e),
    fun e => dt.2.2 (congrArg n.rep e)⟩,_,n.mem i,_,n.mem j,_,n.mem l,h⟩

lemma inherited (uniform : UniformQuotients T H) (h : Reflective T) :
    Reflective (Quotient T H A) := by
  have := n.nonempty
  rw [n.quotient_eq uniform]
  obtain ⟨k,c⟩ := h
  exact ⟨k,c.pull n.injective⟩

end Node

namespace Node

variable (n : Node T H A)
include n

lemma children_union [Fintype X] (B : Finset (Fin (H.arity A))) (b : SNSet (Quotient T H A) B) :
    SNSet T (region fun x => ∃ i ∈ B, x ∈ H.child A i) := by
  intro a d c
  simp only [mem_region]
  rintro ⟨i,ib,ai⟩ ⟨j,jb,dj⟩ out
  by_cases ca : c ∈ A
  · obtain ⟨l,cl⟩ := n.cover ca
    have lb : l ∉ B := fun h => out ⟨l,h,cl⟩
    by_cases ij : i = j
    · subst j
      exact (n.child i).2.2.1 _ _ _ ai dj (fun t => out ⟨i,ib,t⟩)
    have il : i ≠ l := fun t => lb (t ▸ ib)
    have jl : j ≠ l := fun t => lb (t ▸ jb)
    have no := b _ _ _ ib jb lb
    exact ⟨fun t => no.1 ⟨⟨il,ij,jl.symm⟩,a,ai,c,cl,d,dj,t⟩,
      fun t => no.2 ⟨⟨jl,Ne.symm ij,il.symm⟩,d,dj,c,cl,a,ai,t⟩⟩
  exact n.sn _ _ _ ((n.child i).2.1.1 ai) ((n.child j).2.1.1 dj) ca

lemma trivial [Fintype X] : SNTrivial (Quotient T H A) := by
  intro B b
  by_cases sm : B.card ≤ 1
  · exact .inl sm
  right
  let U := region fun x => ∃ i ∈ B, x ∈ H.child A i
  have su : SNSet T U := n.children_union B b
  have ua : U ⊆ A := by
    intro x h
    obtain ⟨i,_,t⟩ := mem_region.mp h
    exact (n.child i).2.1.1 t
  obtain ⟨i,ib⟩ := card_pos.mp (by omega : 0 < B.card)
  have eq : A ⊆ U := by
    by_contra no
    have lt : H.child A i ⊂ U := by
      refine ⟨fun x h => mem_region.mpr ⟨i,ib,h⟩,?_⟩
      intro sub
      apply sm
      apply card_le_one_iff.mpr
      have aux {j} (jb : j ∈ B) : j = i :=
        n.unique (n.mem j) (sub (mem_region.mpr ⟨j,jb,n.mem j⟩))
      exact fun _ _ p q => (aux p).trans (aux q).symm
    exact (n.child i).2.2.2 U lt ⟨ua,no⟩ su
  apply (card_eq_iff_eq_univ B).mpr
  ext j
  refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
  obtain ⟨l,lb,t⟩ := mem_region.mp (eq ((n.child j).2.1.1 (n.mem j)))
  exact n.unique t (n.mem j) ▸ lb

end Node

end ReflectiveLevel
