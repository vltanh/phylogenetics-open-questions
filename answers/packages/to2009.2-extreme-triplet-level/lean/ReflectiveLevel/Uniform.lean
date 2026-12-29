module

public import ReflectiveLevel.Hierarchy

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {H : Hierarchy X} {A B C : Finset X} {i j l : Fin (H.arity A)}

lemma Close.replace_first (s : Sel E S) (p : Close S a b c) (q : Close S a x b) :
    Close S x b c := by
  obtain ⟨u,ua,ub,uc⟩ := p
  obtain ⟨v,va,vx,vb⟩ := q
  have uv := (same_branch s ua va).resolve_right (fun r => vb (r.trans ub))
  exact ⟨u,uv.trans vx,ub,uc⟩

lemma Close.replace_out (s : Sel E S) (p : Close S a b c) (q : Close S c x a) :
    Close S a b x := by
  obtain ⟨u,ua,ub,uc⟩ := p
  obtain ⟨v,vc,vx,va⟩ := q
  refine ⟨u,ua,ub,fun ux => ?_⟩
  exact (same_branch s ux vx).elim (fun r => uc (r.trans vc)) (fun r => va (r.trans ua))

lemma SNSet.clade [Fintype V] {i j l : X} (g : Real E ρ L) (s : Sel E S)
    (h : SNSet (Shown E L) A) (ia : i ∈ A) (ja : j ∈ A) (la : l ∉ A) :
    Close S (L i) (L j) (L l) := by
  have il : i ≠ l := fun e => la (e ▸ ia)
  have jl : j ≠ l := fun e => la (e ▸ ja)
  by_cases ij : i = j
  · subst j
    exact ⟨_,.refl,.refl,fun p => g.incomparable il (path_sub s.sub p)⟩
  have out := h _ _ _ ia ja la
  rcases resolution g s ⟨ij,il,jl⟩ with t|t|t
  · exact t
  · exact (out.1 ⟨⟨il,ij,jl.symm⟩,S,s,t⟩).elim
  exact (out.2 ⟨⟨jl,Ne.symm ij,il.symm⟩,S,s,t⟩).elim

lemma uniform_of_shown [Fintype V] (g : Real E ρ L)
    (valid : ValidHierarchy (Shown E L) H) :
    UniformQuotients (Shown E L) H := by
  intro A sn big i j l dt a ai b bj c cl
  have n : Node (Shown E L) H A := ⟨shown_wf _ _,shown_dense g,valid,sn,big⟩
  have ne {i j : Fin (H.arity A)} {x y : X} (p : x ∈ H.child A i)
      (q : y ∈ H.child A j) (neq : i ≠ j) : x ≠ y :=
    fun t => neq (n.unique (t ▸ p) q)
  refine ⟨?_,fun p => ⟨dt,a,ai,b,bj,c,cl,p⟩⟩
  rintro ⟨_,x,xi,y,yj,z,zl,_,S,s,p⟩
  have a' := SNSet.clade g s (n.child i).2.2.1 xi ai (fun t => dt.1 (n.unique t yj))
  have b' := SNSet.clade g s (n.child j).2.2.1 yj bj (fun t => dt.1 (n.unique ai t))
  have c' := SNSet.clade g s (n.child l).2.2.1 zl cl (fun t => dt.2.1 (n.unique ai t))
  exact ⟨⟨ne ai bj dt.1,ne ai cl dt.2.1,ne bj cl dt.2.2⟩,
    S,s,(((p.replace_first s a').swap.replace_first s b').swap.replace_out s c')⟩

lemma uniform_reflection (h : Reflective T) (valid : ValidHierarchy T H) :
    UniformQuotients T H := by
  obtain ⟨k,s,N,b,_,rfl⟩ := h
  rw [display_eq b] at valid ⊢
  exact uniform_of_shown (graph b) valid

end ReflectiveLevel
