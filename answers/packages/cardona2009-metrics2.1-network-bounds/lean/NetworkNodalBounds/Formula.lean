module

public import NetworkNodalBounds.Encode
public import NetworkNodalBounds.Travel

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

theorem program_valid {n : ℕ} (p : Plan n) : p.net.IsTCTC := by
  exact p.decoded

theorem program_complete {n : ℕ} (N : Network n) (h : N.IsTCTC) :
    ∃ (p : Plan n) (e : N.Vertex ≃ p.Port), e N.root = p.net.root ∧
    (∀ i, e (N.label i) = p.tip i) ∧ ∀ u v, N.arc u v = p.net.arc (e u) (e v) := by
  obtain ⟨a⟩ := wiring h
  obtain ⟨e,he⟩ := a.realize
  exact ⟨a.plan,e,he.root,he.leaf,he.edge⟩

theorem split_recurrence {n : ℕ} (p : Plan n) (i j : Fin n) :
    p.entryLength i j = p.net.split i j := by
  exact p.length_eq _ _

theorem plan_exists (hn : 2 ≤ n) : Nonempty (Plan n) := by
  let r : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨1,by omega⟩
  let p : Program n := ⟨r,fun i => if i = r then r else t,
    fun i j => decide (i = r ∧ j ≠ r)⟩
  refine ⟨p,by simp [p,r],?_,fun j h => ⟨r,by simp [p,h]⟩⟩
  intro i j h
  obtain ⟨rfl,hj⟩ := of_decide_eq_true h
  simp [p,hj]
  exact show r < t from Nat.zero_lt_succ _

theorem side_bound (p q : Plan n) (s : Finset (Pairs n)) :
    p.side s + q.side (univ \ s) ≤ nodal p.net q.net + (places n).card * (2*n) := by
  have hc : (places n).card * (2*n) = ∑ _ ∈ places n, 2*n := by simp
  rw [hc]
  unfold Plan.side nodal places
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [split_recurrence,mem_sdiff,mem_univ,true_and]
  have := p.split_bound x.1 x.2
  have := q.split_bound x.1 x.2
  split_ifs <;> omega

theorem side_eq (p q : Plan n) :
    ∃ s : Finset (Pairs n), p.side s + q.side (univ \ s) =
      nodal p.net q.net + (places n).card * (2*n) := by
  let s : Finset (Pairs n) := univ.filter fun x => q.net.split x.1 x.2 ≤ p.net.split x.1 x.2
  refine ⟨s,?_⟩
  have hc : (places n).card * (2*n) = ∑ _ ∈ places n, 2*n := by simp
  rw [hc]
  unfold Plan.side nodal places
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [split_recurrence,s,mem_sdiff,mem_filter,mem_univ,true_and]
  have := p.split_bound x.1 x.2
  have := q.split_bound x.1 x.2
  split_ifs <;> omega

theorem plan_upper (p q : Plan n) : nodal p.net q.net ≤ diameterFormula n := by
  obtain ⟨s,he⟩ := side_eq p q
  have h := le_sup (s:=univ) (f:=fun s : Finset (Pairs n) =>
    supportValue s + supportValue (univ \ s)) (mem_univ s)
  have hp : p.side s ≤ supportValue s := le_sup (f:=fun t : Plan n => t.side s) (mem_univ _)
  have hq : q.side (univ \ s) ≤ supportValue (univ \ s) :=
    le_sup (f:=fun t : Plan n => t.side (univ \ s)) (mem_univ _)
  unfold diameterFormula
  omega

theorem formula_upper (h : N.IsTCTC) (g : M.IsTCTC) :
    nodal N M ≤ diameterFormula n := by
  obtain ⟨p,e,a,b,c⟩ := program_complete N h
  obtain ⟨q,f,d,i,j⟩ := program_complete M g
  have u : Relabel N p.net e := ⟨a,b,c⟩
  have v : Relabel M q.net f := ⟨d,i,j⟩
  have he : nodal N M = nodal p.net q.net := by
    unfold nodal
    simp only [u.split h.valid (program_valid p).valid,v.split g.valid (program_valid q).valid]
  rw [he]
  exact plan_upper _ _

theorem exact_diameter (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {d : ℕ | ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ nodal N M = d}
      (diameterFormula n) := by
  refine ⟨?_,?_⟩
  · have := plan_exists hn
    obtain ⟨s,_,hs⟩ := exists_mem_eq_sup univ univ_nonempty
      (fun s : Finset (Pairs n) => supportValue s + supportValue (univ \ s))
    obtain ⟨p,_,hp⟩ := exists_mem_eq_sup univ univ_nonempty (fun p : Plan n => p.side s)
    obtain ⟨q,_,hq⟩ := exists_mem_eq_sup univ univ_nonempty
      (fun q : Plan n => q.side (univ \ s))
    refine ⟨_,_,program_valid p,program_valid q,(plan_upper p q).antisymm ?_⟩
    rw [diameterFormula,hs,supportValue,supportValue,hp,hq]
    have := side_bound p q s
    omega
  rintro d ⟨_,_,h,g,rfl⟩
  exact formula_upper h g

end NetworkNodalBoundsChallenge
