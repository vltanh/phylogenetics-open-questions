module

public import NetworkNodalBounds.Rows

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

theorem depth_envelope {n : ℕ} (hn : 2 ≤ n) (N : Network n) (hN : N.IsTCTC) :
    ∃ birthOrder : Fin n ≃ Fin n,
      ∀ j, N.depth (birthOrder j) ≤ depthCapacity n j.val := by
  obtain ⟨p,h,_⟩ := canonical N hN
  refine ⟨p.order.symm,fun j => ?_⟩
  have he : p.rank univ (p.order.symm j) = j.val :=
    congrArg Fin.val (p.order.apply_symm_apply j)
  have hd := p.depth_cap (p.order.symm j)
  rw [he] at hd
  rw [h,depthCapacity]
  split <;> omega

theorem level_sum (n c : ℕ) :
    2 * ∑ i ∈ range n, (i - 1 - c) = (n-2-c) * (n-2-c+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.mul_add,ih]
    by_cases h : n ≤ c+1
    · have h₁ : n-2-c = 0 := by omega
      have h₂ : n+1-2-c = 0 := by omega
      have h₃ : n-1-c = 0 := by omega
      rw [h₁,h₂,h₃]
    rw [show n+1-2-c = n-2-c+1 by omega,show n-1-c=n-2-c+1 by omega]
    ring

theorem two_caps (hn : 3 ≤ n) (c : ℕ) (hc : c = (n-2)/2) :
    n * (n-2+c) + 2 * ∑ i ∈ range n, (i - 1 - c) =
      n * (2*n-4) - (n-1)^2/4 := by
  rw [level_sum]
  rcases (show n = 2*c+2 ∨ n = 2*c+3 from by omega) with a|a
  · rw [a,show 2*c+2-2 = 2*c by omega,show 2*c-c=c by omega,
      show 2*(2*c+2)-4=4*c by omega,show 2*c+2-1=2*c+1 by omega]
    have h : (2*c+1)^2/4 = c*c+c := by
      rw [show (2*c+1)^2 = 4*(c*c+c)+1 by ring];omega
    rw [h]
    exact Nat.eq_sub_of_add_eq (by ring)
  rw [a,show 2*c+3-2 = 2*c+1 by omega,show 2*c+1-c=c+1 by omega,
    show 2*(2*c+3)-4=4*c+2 by omega,show 2*c+3-1=2*c+2 by omega]
  have h : (2*c+2)^2/4 = (c+1)^2 := by
    rw [show (2*c+2)^2 = 4*(c+1)^2 by ring];omega
  rw [h]
  exact Nat.eq_sub_of_add_eq (by ring)

theorem network_upper_bound {n : ℕ} (hn : 3 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) :
    nodal N M ≤ upperValue n := by
  let c := (n-2)/2
  obtain ⟨p,hp⟩ := depth_envelope (by omega) N hN
  obtain ⟨q,hq⟩ := depth_envelope (by omega) M hM
  let excess := fun i : ℕ => i - 1 - c
  have hr (i : Fin n) : row N M i ≤
      (n-1) * ((n-2+c) + excess (p.symm i).val + excess (q.symm i).val) := by
    let w := (n-2+c) + excess (p.symm i).val + excess (q.symm i).val
    have hh (j : Fin n) (hj : j ∈ univ.erase i) : gap (N.split i j) (M.split i j) ≤ w := by
      have hi := (mem_erase.mp hj).1.symm
      have hm := hp (p.symm i)
      have hq' := hq (q.symm i)
      rw [p.apply_symm_apply] at hm
      rw [q.apply_symm_apply] at hq'
      have := split_le hN.valid i j
      have := split_le hM.valid i j
      have := split_pos hN hi
      have := split_pos hM hi
      unfold w excess gap
      unfold depthCapacity at hm hq'
      split_ifs at hm hq' <;> omega
    simpa [row,w,card_erase_of_mem] using sum_le_sum hh
  rw [nodal_rows]
  apply (sum_le_sum (s:=univ) (fun i _ => hr i)).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,total_rows excess p.symm,total_rows excess q.symm,
    Nat.add_assoc,← two_mul,upperValue]
  exact le_of_eq (congrArg (fun x => (n-1)*x) (two_caps hn c rfl))

end NetworkNodalBoundsChallenge
