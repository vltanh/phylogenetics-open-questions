module

public import TripletMax.Branches
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}
variable {l r : Tree} {L : List ℕ}

theorem peak_exact {n : ℕ} (h : 0 < n) : n*(n+1) = 2*peak n+2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · subst n; rfl
    have old := ih (by omega)
    have eq : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
    unfold peak
    omega

theorem peak_plus {n : ℕ} (h : 0 < n) : peak (n+1) = peak n + (n+1) := by
  have eq : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by ring
  have a := peak_exact h
  have b := peak_exact (n := n+1) (by omega)
  omega

theorem peak_split {p q : ℕ} (a : 0 < p) (b : 0 < q) :
    peak (p+q) = peak p + peak q + (p+q) + (p-1)*(q-1) := by
  have eq : (p+q)*(p+q+1)+2 = p*(p+1)+q*(q+1)+2*(p+q)+2*((p-1)*(q-1)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have r₁ := peak_exact a
  have r₂ := peak_exact b
  have r₃ := peak_exact (Nat.add_pos_left a q)
  omega

theorem depth_join (d : Disjoint (leaves l) (leaves r)) :
    depthSum (.fork l r) = depthSum l + depthSum r + ((leaves l).card + (leaves r).card) := by
  have left : ∀ x ∈ leaves l, depth (.fork l r) {x} = depth l {x} + 1 := by
    intro x hx
    simp [depth,lca,hx]
  have right : ∀ x ∈ leaves r, depth (.fork l r) {x} = depth r {x} + 1 := by
    intro x hx
    have no : x ∉ leaves l := disjoint_right.mp d hx
    simp [depth,lca,no,hx]
  unfold depthSum
  rw [leaves,sum_union d,sum_congr rfl left,sum_congr rfl right,sum_add_distrib,
    sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

theorem swap_depth (d : Disjoint (leaves l) (leaves r)) (ha : A.Nonempty) :
    depth (.fork l r) A = depth (.fork r l) A := by
  by_cases h : A ⊆ leaves l
  · simp [depth,lca,h,not_both ha d.symm h]
  · simp only [depth,lca,ite_eq_right h]
    split <;> rfl

theorem order_flip (d : Disjoint (leaves l) (leaves r))
    (h : OrderModel (.fork l r) L) : OrderModel (.fork r l) L := by
  obtain ⟨a,b⟩ := h
  rw [leaves,union_comm] at a b
  refine ⟨a,fun u hu v hv ne => ?_⟩
  rw [← swap_depth d (by simp)]
  exact b u hu v hv ne

theorem order_single {x : ℕ} (a : leaves l = {x}) (d : Disjoint (leaves l) (leaves r))
    (h : OrderModel r L) : OrderModel (.fork l r) (x::L) := by
  have no : x ∉ leaves r := disjoint_left.mp d (by simp [a])
  obtain ⟨⟨nd,q⟩,b⟩ := h
  refine ⟨⟨List.nodup_cons.mpr ⟨fun k => no (q ▸ List.mem_toFinset.mpr k),nd⟩,
    by simp [leaves,q,a]⟩,?_⟩
  intro u hu v hv ne
  rw [leaves,a] at hu hv
  simp only [mem_union,mem_singleton] at hu hv
  have nz : ¬ ({u,v} : Clade) ⊆ leaves l := by
    intro bad
    have f := bad (mem_insert_self u {v})
    have g := bad (mem_insert_of_mem (mem_singleton_self v))
    simp only [a,mem_singleton] at f g
    exact ne (f.trans g.symm)
  by_cases left : u = x
  · subst u
    simp [depth,lca,insert_subset_iff,nz,no,earlier]
  by_cases right : v = x
  · subst v
    simp [depth,lca,insert_subset_iff,nz,no,earlier]
  have h₁ := hu.resolve_left left
  have h₂ := hv.resolve_left right
  have step : depth (.fork l r) {u,v} = depth r {u,v} + 1 := by
    simp [depth,lca,nz,insert_subset_iff,h₁,h₂]
  rw [step,b u h₁ v h₂ ne,earlier,earlier,List.idxOf_cons_ne _ (Ne.symm left),
    List.idxOf_cons_ne _ (Ne.symm right)]
  omega

theorem order_leaf (x : ℕ) : OrderModel (.leaf x) [x] := by
  simp [OrderModel,orderOn,leaves]

/-- `lem:order` Maximum external path length and the induced order. -/
theorem depth_order (ht : WellFormed t) :
    depthSum t ≤ peak (leaves t).card ∧
    (depthSum t = peak (leaves t).card → ∃ L, OrderModel t L) := by
  induction t with
  | leaf x => exact ⟨by simp [depthSum,depth,lca,leaves,peak],fun _ => ⟨[x],order_leaf _⟩⟩
  | fork l r il ir =>
    obtain ⟨hl,hr,d⟩ := ht
    obtain ⟨bl,ml⟩ := il hl
    obtain ⟨br,mr⟩ := ir hr
    have a := card_pos.mpr (leaves_live l)
    have b := card_pos.mpr (leaves_live r)
    rw [depth_join d,leaves,card_union_of_disjoint d,peak_split a b]
    refine ⟨by omega,fun h => ?_⟩
    have zero : ((leaves l).card-1)*((leaves r).card-1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp zero with e | e
    · obtain ⟨x,eq⟩ := card_eq_one.mp (show (leaves l).card = 1 by omega)
      obtain ⟨L,m⟩ := mr (by omega)
      exact ⟨x::L,order_single eq d m⟩
    · obtain ⟨x,eq⟩ := card_eq_one.mp (show (leaves r).card = 1 by omega)
      obtain ⟨L,m⟩ := ml (by omega)
      exact ⟨x::L,order_flip d.symm (order_single eq d.symm m)⟩

theorem extend_order {x : ℕ} (d : x ∉ leaves r)
    (h : depthSum r = peak (leaves r).card) (m : OrderModel r L) :
    depthSum (.fork (.leaf x) r) = peak (leaves (.fork (.leaf x) r)).card ∧
    OrderModel (.fork (.leaf x) r) (x::L) := by
  have dis : Disjoint (leaves (.leaf x)) (leaves r) := by simp [leaves,d]
  refine ⟨?_,order_single rfl dis m⟩
  rw [depth_join dis,fork_sizes dis,h,leaves,card_singleton,
    Nat.add_comm 1,peak_plus (card_pos.mpr (leaves_live r))]
  simp [depthSum,depth,leaves,lca]

/-- `lem:order` Realization of an arbitrary label order. -/
theorem order_exists (h : orderOn X L) (non : X.Nonempty) :
    ∃ t, On X t ∧ depthSum t = peak X.card ∧ OrderModel t L := by
  obtain ⟨h,rfl⟩ := h
  induction L with
  | nil => simp at non
  | cons x L ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp h
    by_cases empty : L = []
    · subst L
      exact ⟨.leaf x,by simp [On,WellFormed,leaves],by simp [depthSum,leaves,depth,peak,lca],
        order_leaf _⟩
    have live : L.toFinset.Nonempty := by
      obtain ⟨y,ys,eq⟩ := List.exists_cons_of_ne_nil empty
      exact ⟨y,by simp [eq]⟩
    obtain ⟨r,hr,eq,m⟩ := ih nd live
    have no : x ∉ leaves r := by simpa [hr.2] using nx
    obtain ⟨a,b⟩ := extend_order no (by rwa [hr.2]) m
    have good : On (x::L).toFinset (.fork (.leaf x) r) :=
      ⟨⟨trivial,hr.1,by simp [leaves,no]⟩,by simp [leaves,hr.2]⟩
    rw [good.2] at a
    exact ⟨_,good,a,b⟩

end TripletMax
