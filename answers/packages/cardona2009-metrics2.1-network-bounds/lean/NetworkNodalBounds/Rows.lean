module

public import NetworkNodalBounds.Formula
public import NetworkNodalBounds.Allowance

public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

def gap (x y : ℕ) := x-y+(y-x)

def row (N M : Network n) (i : Fin n) :=
  ∑ j ∈ univ.erase i, gap (N.split i j) (M.split i j)

theorem nodal_rows (N M : Network n) : nodal N M = ∑ i, row N M i := by
  unfold nodal row gap
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← filter_ne',sum_filter]
  exact sum_congr rfl (fun j _ => by simp only [ne_comm])

theorem total_rows (f : ℕ → ℕ) (e : Fin n ≃ Fin n) :
    ∑ i, f (e i).val = ∑ r ∈ range n, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem canonical (N : Network n) (h : N.IsTCTC) :
    ∃ p : Plan n, N.depth = p.net.depth ∧ N.split = p.net.split := by
  obtain ⟨p,e,a,b,c⟩ := program_complete N h
  have he : Relabel N p.net e := ⟨a,b,c⟩
  exact ⟨p,funext he.depth,funext fun i => funext (he.split h.valid (program_valid _).valid i)⟩

theorem plan_allowance (hn : 2 ≤ n) (p q : Plan n) (i : Fin n) :
    300 * row p.net q.net i + (slack (n-1) (p.order i).val)^2 +
      (slack (n-1) (q.order i).val)^2 ≤
      (n-1) * (300*(n-2) + 60*(n-1)) + 128*(n-1)^2 := by
  let s := (univ.erase i).filter (fun j => q.net.split i j ≤ p.net.split i j)
  let t := univ.erase i \ s
  have hs : s ⊆ univ.erase i := filter_subset _ _
  have ht : t ⊆ univ.erase i := sdiff_subset
  have hc : t.card + s.card = n-1 := by
    have h := card_sdiff_add_card_eq_card hs
    simpa [card_erase_of_mem, t] using h
  have ha := allowance hn p i s (fun h => notMem_erase i _ (hs h))
  have hb := allowance hn q i t (fun h => notMem_erase i _ (ht h))
  have hw : row p.net q.net i ≤
      (∑ j ∈ t, (q.net.split i j-1)) + ∑ j ∈ s, (p.net.split i j-1) := by
    unfold row
    rw [← sum_sdiff hs]
    refine Nat.add_le_add (sum_le_sum ?_) (sum_le_sum ?_)
    · intro j hj
      have hne := (mem_erase.mp (ht hj)).1.symm
      have := split_pos p.decoded hne
      have hh : ¬q.net.split i j ≤ p.net.split i j := fun h =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨ht hj,h⟩)
      unfold gap
      omega
    intro j hj
    have hne := (mem_erase.mp (hs hj)).1.symm
    have := split_pos q.decoded hne
    have hh : q.net.split i j ≤ p.net.split i j := (mem_filter.mp hj).2
    unfold gap
    omega
  have hx := congrArg (fun z => z * (300*(n-2) + 60*(n-1))) hc
  simp only [Nat.add_mul] at hx
  omega

theorem refined_upper {n : ℕ} (hn : 2 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) : nodal N M ≤ refinedValue n := by
  obtain ⟨p,_,hp⟩ := canonical _ hN
  obtain ⟨q,_,hq⟩ := canonical _ hM
  have he : nodal N M = nodal p.net q.net := by unfold nodal;rw [hp,hq]
  have hh := sum_le_sum (s:=univ) (fun i _ => plan_allowance hn p q i)
  have h₁ := total_rows (fun i => (slack (n-1) i)^2) p.order
  have h₂ := total_rows (fun i => (slack (n-1) i)^2) q.order
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h₁,h₂,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  rw [he,nodal_rows]
  unfold refinedValue
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 300)).mpr
  omega

end NetworkNodalBoundsChallenge
