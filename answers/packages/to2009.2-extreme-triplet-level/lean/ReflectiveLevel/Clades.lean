module

public import ReflectiveLevel.Rank

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {i j l m : X}

def Stable (E : V → V → Prop) (L : X → V) (m : X) :=
  ∀ ⦃i j l⦄, i ≠ m → j ≠ m → l ≠ m → ∀ ⦃S R⦄,
    Sel E S → Sel E R → Close S (L i) (L j) (L l) → Close R (L i) (L j) (L l)

lemma rank_stable [Fintype V] [Fintype X] (tr : SNTrivial T)
    (g : Real E ρ L) (d : Contains T (Shown E L)) (h : mass E ≤ 1) (t : Join E z)
    (pos : Path E z (L m)) (neg : ¬ Path E z (L i)) : Stable E L m := by
  have one := (tr.cluster (rank_closed h t) g.toFrame d).resolve_right (fun p => neg (p _))
  exact fun _ _ _ a b c _ _ s r => rank_away h t s r (fun p => a (one p pos))
    (fun p => b (one p pos)) (fun p => c (one p pos))

lemma Stable.transport {W : Type} [Fintype W] {D : W → W → Prop} {σ} {M : X → W}
    (h : Stable E L m) (g : Real D σ M) (inc : Contains (Shown D M) (Shown E L)) :
    Stable D M m := by
  intro i j l ni nj nl S R s r p
  have il : i ≠ l := by
    rintro rfl
    exact p.elim (fun _ t => t.2.2 t.1)
  have jl : j ≠ l := by
    rintro rfl
    exact p.elim (fun _ t => t.2.2 t.2.1)
  by_cases ij : i = j
  · subst j
    exact ⟨_,.refl,.refl,fun t => g.incomparable il (path_sub r.sub t)⟩
  have dt : DistinctTriple i j l := ⟨ij,il,jl⟩
  obtain ⟨_,U,u,a⟩ := inc _ _ _ ⟨dt,S,s,p⟩
  rcases resolution g r dt with q|q|q
  · exact q
  · obtain ⟨_,F,f,b⟩ := inc i l j ⟨⟨il,ij,jl.symm⟩,R,r,q⟩
    exact (conflict f (h ni nj nl u f a) b).elim
  obtain ⟨_,F,f,b⟩ := inc j l i ⟨⟨jl,Ne.symm ij,il.symm⟩,R,r,q⟩
  exact (conflict f (h ni nj nl u f a).swap b).elim

lemma SNTrivial.separate [Fintype X] (tr : SNTrivial T) {P : X → Prop}
    (sn : SNSet T (region P)) (ne : i ≠ j) (pi : P i) (pj : P j) (nl : ¬ P l) : False := by
  rcases tr _ sn with sm|big
  · exact ne (card_le_one_iff.mp sm (mem_region.mpr pi) (mem_region.mpr pj))
  apply nl
  apply (mem_region (v:=l) (P:=P)).mp
  rw [eq_univ_of_card _ big]
  exact mem_univ _

lemma span_sn [Fintype X]
    (stable : ∀ R, Sel E R → ∀ x, Close S (L i) (L j) (L x) ↔ Close R (L i) (L j) (L x)) :
    SNSet (Shown E L) (region fun x => ¬ Close S (L i) (L j) (L x)) := by
  intro a b c
  simp only [mem_region,not_not]
  intro pa pb pc
  have pair {R} (r : Sel E R) : Close R (L a) (L b) (L c) := by
    obtain ⟨u,p,q,t⟩ := (stable R r c).mp pc
    exact ⟨u,by_contra fun d => pa ((stable R r a).mpr ⟨u,p,q,d⟩),
      by_contra fun d => pb ((stable R r b).mpr ⟨u,p,q,d⟩),t⟩
  constructor
  · rintro ⟨_,R,r,t⟩
    exact conflict r (pair r) t
  rintro ⟨_,R,r,t⟩
  exact conflict r (pair r).swap t

lemma arm_sn [Fintype X]
    (stable : ∀ R, Sel E R → ∀ x, Close S (L i) (L x) (L l) ↔ Close R (L i) (L x) (L l)) :
    SNSet (Shown E L) (region fun x => Close S (L i) (L x) (L l)) := by
  intro a b c
  simp only [mem_region]
  intro pa pb pc
  have pair {R} (r : Sel E R) : Close R (L a) (L b) (L c) := by
    obtain ⟨u,p,q,t⟩ := (stable R r a).mp pa
    obtain ⟨v,f,e,d⟩ := (stable R r b).mp pb
    rcases same_branch r p f with h|h
    · exact ⟨u,q,h.trans e,fun z => pc ((stable R r c).mpr ⟨u,p,z,t⟩)⟩
    exact ⟨v,h.trans q,e,fun z => pc ((stable R r c).mpr ⟨v,f,z,d⟩)⟩
  constructor
  · rintro ⟨_,R,r,t⟩
    exact conflict r (pair r) t
  rintro ⟨_,R,r,t⟩
  exact conflict r (pair r).swap t

lemma no_span [Fintype X] (tr : SNTrivial (Shown E L))
    (dt : DistinctTriple i j l) (stable : Stable E L l)
    (p : ∀ R, Sel E R → Close R (L i) (L j) (L l)) : False := by
  obtain ⟨S,s⟩ := exists_sel E
  have same (R) (r : Sel E R) (x) : Close S (L i) (L j) (L x) ↔ Close R (L i) (L j) (L x) := by
    by_cases eq : x = l
    · subst x
      exact iff_of_true (p _ s) (p _ r)
    exact ⟨stable dt.2.1 dt.2.2 eq s r,stable dt.2.1 dt.2.2 eq r s⟩
  apply tr.separate (span_sn same) dt.1 _ _ (l:=l)
  · exact not_not.mpr (p _ s)
  · rintro ⟨_,f,_,d⟩
    exact d f
  rintro ⟨_,_,f,d⟩
  exact d f

lemma no_arm [Fintype X] (tr : SNTrivial (Shown E L))
    (dt : DistinctTriple i j l) (stable : Stable E L j)
    (p : ∀ R, Sel E R → Close R (L i) (L j) (L l)) : False := by
  obtain ⟨S,s⟩ := exists_sel E
  have same (R) (r : Sel E R) (x) : Close S (L i) (L x) (L l) ↔ Close R (L i) (L x) (L l) := by
    by_cases eq : x = j
    · subst x
      exact iff_of_true (p _ s) (p _ r)
    exact ⟨stable dt.1 eq dt.2.2.symm s r,stable dt.1 eq dt.2.2.symm r s⟩
  have pi : Close S (L i) (L i) (L l) := by
    obtain ⟨u,f,_,t⟩ := p _ s
    exact ⟨u,f,f,t⟩
  apply tr.separate (arm_sn same) dt.1 pi (p _ s) (l:=l)
  rintro ⟨_,_,f,d⟩
  exact d f

end ReflectiveLevel
