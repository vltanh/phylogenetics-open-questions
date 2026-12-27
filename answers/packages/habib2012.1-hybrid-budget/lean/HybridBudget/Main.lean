module

public import HybridBudget.Solver
public import HybridBudget.Sharp
public import HybridBudget.Pairing
public import HybridBudget.Diamond

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {P Q R W U : Profile} {A B : Finset ℕ} {i j l : ℕ} {f g : Equiv.Perm ℕ}

theorem coreExists {P : Profile} : ∃ Q, Relation.ReflTransGen Reduces P Q ∧ Irreducible Q :=
  terminal P

theorem coreSearch {P Q : Profile} {k r : ℕ}
    (d : Dense P.2 P.1) (hn : P.1.Nonempty)
    (h : Relation.ReflTransGen Reduces P Q) :
    Feasible P.1 P.2 k r ↔ ∃ b, Solver.optimum Q.1 Q.2 k = some b ∧ b ≤ r := by
  suffices ∀ U, Path Reduces P U → U.1.Nonempty ∧
      (Feasible P.1 P.2 k r ↔ Feasible U.1 U.2 k r) by
    obtain ⟨p,s⟩ := this _ h
    exact s.trans (exactSearch (chain_dense d h).1 p)
  intro U v
  induction v with
  | refl => exact ⟨hn,Iff.rfl⟩
  | tail p e ih =>
    obtain ⟨D,x,a,rfl⟩ := e.cut
    exact ⟨⟨x,reduced_in _ _ _⟩,ih.2.trans
      (pruneSN e.1 a.sub a.sn a.dom a.tree)⟩

lemma contains_module {m : ℕ} {X S : Finset ℕ} {T : Table} {A : Fin m → Group}
    (h : Modules X T A) (s : S ⊆ X) (d : SNSet T S) (size : 2 ≤ S.card) :
    ∃ i, groupTaxa (A i) ⊆ S := by
  obtain ⟨x,u,y,v,ne⟩ := one_lt_card.mp size
  obtain ⟨i,p,rfl⟩ := h.cases (s u)
  obtain ⟨j,q,rfl⟩ := h.cases (s v)
  refine ⟨i,?_⟩
  rcases laminar h.1 (h.part i) s (h.sn i) d with dis|sub|sub
  · exact (disjoint_left.mp dis (group_mem _ p) u).elim
  · exact sub
  obtain rfl := h.same (sub v) (group_mem _ q)
  intro x px
  obtain ⟨k,rfl⟩ := group_cases px
  by_cases a : p = k
  · subst k;exact u
  by_cases b : q = k
  · subst k;exact v
  exact (d _ (h.inner_demand i a (fun e => ne (congrArg (A i) e)) (Ne.symm b))).1 ⟨u,v⟩

theorem modulesIrreducible {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) : Irreducible (X,T) := by
  intro Q e
  obtain ⟨S,x,r,_⟩ := e.cut
  obtain ⟨i,u⟩ := contains_module hA r.sub r.sn r.size
  obtain ⟨N,L,g,p,_,q,_⟩ := to_raw r.tree
  have b : Required (Arc N) L A {i} := by
    refine ⟨?_,?_⟩
    · intro j hj a b c ab ac bc
      obtain rfl := mem_singleton.mp hj
      have v : (Triplet.mk (A j a) (A j b) (A j c)).valid S :=
        ⟨u (group_mem _ _),u (group_mem _ _),u (group_mem _ _),(hA.inj j).ne ab,
          (hA.inj j).ne ac,(hA.inj j).ne bc⟩
      exact p.demand ((demand_restrict v).mpr (hA.inner_demand _ ab ac bc))
    intro j l hj hl ne
    exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hl).symm)).elim
  have z := b.at_least_two g.toFrame (singleton_nonempty _)
  omega

end HybridBudget
