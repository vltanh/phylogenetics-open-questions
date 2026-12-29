module

public import SparseMasn.Tables

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


theorem displayed_optimum (g : G.Represents N) (h : H.Represents M) :
    Optimal G H (N.root,false) (M.root,false) T ↔ Agreement N M T := by
  simp only [Optimal,Agreement,g.1,h.1]

theorem agreement_result (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (pn : N.Partition D B) (pm : M.Partition D C)
    (s : State v → State w → ℕ) (ok : Consistent N.states B M.states C s) :
    Best N.states M.states (resolve N.states B M.states C s) ∧
    ∃ T, Agreement N M T ∧
      resolve N.states B M.states C s (N.root,false) (M.root,false) = T.leafCount := by
  have ng := Network.represents vn ln
  have mh := Network.represents vm lm
  rw [compressed_exact vn vm ng mh (partition_linear vn ln pn) (partition_linear vm lm pm) ok]
  have h := best_exists vn ng M.states
  obtain ⟨T,m,e⟩ := h (N.root,false) (M.root,false)
  exact ⟨h,T,(displayed_optimum ng mh).mp m,e⟩

theorem subquadratic_agreement (N : Network n v) (M : Network n w)
    (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne) :
    ∃ B C, N.Partition (stride n) B ∧ M.Partition (stride n) C ∧
      Linear N.states B ∧ Linear M.states C ∧
      (∀ u, #(boundary N.states B u) ≤ 2) ∧ (∀ z, #(boundary M.states C z) ≤ 2) ∧
      work N.states B M.states C ^ 3 ≤ 6464^3 * n^5 ∧
      (∃ A R, Filled N.states B M.states C (masked N.states B M.states C) A R) ∧
      ∀ s A R, Filled N.states B M.states C s A R →
        Best N.states M.states (query N.states B M.states C s A R) ∧
        ∃ T, Agreement N M T ∧
          query N.states B M.states C s A R (N.root,false) (M.root,false) = T.leafCount := by
  have pos : 0 < stride n := Nat.succ_pos _
  obtain ⟨B,pn⟩ := Network.partition_exists vn ln (stride n) pos
  obtain ⟨C,pm⟩ := Network.partition_exists vm lm (stride n) pos
  have lg : Linear N.states B := partition_linear vn ln pn
  have lh : Linear M.states C := partition_linear vm lm pm
  have ng := Network.represents vn ln
  have mh := Network.represents vm lm
  refine ⟨B,C,pn,pm,lg,lh,boundary_limit pn,boundary_limit pm,
    subquadratic_cost vn vm ln lm pn pm,
    (fill_tables vn vm ng mh).mpr (masked_consistent vn ng mh.closed lg lh),?_⟩
  intro s A R done
  rw [query_eq vn vm ng mh done.1 done.2.1]
  exact agreement_result vn vm ln lm pn pm s ((fill_tables vn vm ng mh).mp ⟨A,R,done⟩)

end SparseMasn
