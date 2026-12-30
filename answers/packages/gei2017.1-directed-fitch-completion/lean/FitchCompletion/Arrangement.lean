module

public import FitchCompletion.Spine

@[expose] public section

namespace FitchCompletion

open Finset
variable {n : ℕ} {G : Matrix n} {x y : Vertex n}

theorem positions (p : Layout n) : (∑ i, (p i).val) = triangular n :=
  Equiv.sum_comp p Fin.val

theorem up_to (p : Layout n) (d : ℕ) (h : d < n) :
    (∑ i, if (p i).val ≤ d then 1 else 0) = d+1 := by
  change (∑ i, if p i ≤ (⟨d,h⟩ : Fin n) then 1 else 0) = _
  rw [Equiv.sum_comp p (fun i : Fin n => if i ≤ ⟨d,h⟩ then 1 else 0)]
  have sub : univ.filter (fun i : Fin n => i ≤ ⟨d,h⟩) = Iic ⟨d,h⟩ := by ext; simp
  rw [sum_boole, sub, Fin.card_Iic]
  simp

theorem demand_bound (h : Loopless G) : demand G ≤ (n+1)*triangular n := by
  have total : (∑ i : Fin n, ∑ j : Fin n, if j < i then 1 else 0) = triangular n := by
    refine sum_congr rfl (fun i _ => ?_)
    have eq : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
    rw [sum_boole,eq,Fin.card_Iio]
    simp
  have rev : (∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0) = triangular n := by
    rw [sum_comm]
    exact total
  have le : demand G ≤ triangular n + triangular n := by
    conv_rhs => lhs; rw [← total]
    conv_rhs => rhs; rw [← rev]
    simp only [← sum_add_distrib]
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    rcases lt_trichotomy i j with a|rfl|a
    · cases e : G i j <;> simp [incidence,e,a]
    · simp [incidence,h i]
    · cases e : G i j <;> simp [incidence,e,a]
  by_cases z : n = 0
  · subst n
    simp [demand]
  rw [Nat.add_mul,Nat.one_mul]
  have aux := Nat.mul_le_mul_right (triangular n) (show 1 ≤ n by omega)
  rw [one_mul] at aux
  omega

open scoped Classical in
theorem fit_row (G : Matrix n) (p : Layout n) (x : Vertex n) (h : level G p x < n) :
    (∑ y, lost (deletionInput G) (fit G p) x y) +
    (∑ i, if deletionInput G x (.inl i) then 0 else 1) = level G p x + 1 := by
  rw [Fintype.sum_sum_type]
  have eq (a : Aux n) : lost (deletionInput G) (fit G p) x (.inr a) = 0 := by
    simp [lost,deletionInput,fit]
  simp only [eq,sum_const_zero,add_zero]
  rw [← sum_add_distrib,← up_to p _ h]
  refine sum_congr rfl fun i _ => ?_
  have sub := fit_sub G p x (.inl i)
  rw [lost,fit] at *
  split <;> split <;> split <;> first | omega | grind

theorem fit_original (G : Matrix n) (p : Layout n) (i : Fin n) :
    (∑ y, lost (deletionInput G) (fit G p) (.inl i) y) = (p i).val := by
  have h := fit_row G p (.inl i) (p i).isLt
  classical
  have k (j : Fin n) : (if deletionInput G (.inl i) (.inl j) then 0 else 1) =
      if i = j then 1 else 0 := by
    by_cases e : i = j <;> simp [deletionInput,e]
  simp only [k,Fintype.sum_ite_eq,level] at h
  exact Nat.add_right_cancel h

theorem fit_anchor (G : Matrix n) (p : Layout n) (a : Unit) :
    (∑ y, lost (deletionInput G) (fit G p) (.inr (.inl a)) y) = 0 := by
  apply sum_eq_zero
  rintro (i|j) _ <;> simp [lost,deletionInput,fit]

theorem fit_pair (h : Loopless G) (p : Layout n) (i j : Fin n) :
    (∑ y, lost (deletionInput G) (fit G p) (.inr (.inr (i,j))) y) + incidence G i j =
      (p i).val + increment G p i j := by
  classical
  have lv : level G p (.inr (.inr (i,j))) < n := by
    rw [pair_level]
    split <;> omega
  have row := fit_row G p _ lv
  have k (a : Fin n) :
      (if deletionInput G (.inr (.inr (i,j))) (.inl a) then 0 else 1) =
      (if i = a then 1 else 0) + (if j = a then incidence G i j else 0) := by
    by_cases d : i = j
    · subst j
      by_cases e : i = a <;> simp [deletionInput,incidence,h i,h a,e,Ne.symm]
    cases e : G i j <;> simp only [deletionInput,incidence,e] <;> split_ifs <;> grind
  simp only [k,sum_add_distrib,Fintype.sum_ite_eq,level] at row
  omega

/-- `lem:sum` The layout cost is an additive constant plus directed positive differences. -/
theorem fit_identity (h : Loopless G) (p : Layout n) :
    deletions (deletionInput G) (fit G p) = fixedCost G + lengthSum G p := by
  have add :
      (∑ i, ∑ j, ∑ y, lost (deletionInput G) (fit G p) (.inr (.inr (i,j))) y) +
      demand G = n * triangular n + lengthSum G p := by
    rw [demand,← positions p,lengthSum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have q : n * (p i).val = ∑ _ : Fin n, (p i).val := by simp
    rw [q,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun j _ => fit_pair h p i j)
  rw [deletions,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [fit_original,fit_anchor,sum_const_zero,zero_add,positions]
  have cap := demand_bound h
  rw [fixedCost,Nat.add_mul,one_mul]
  rw [Nat.add_mul,one_mul] at cap
  omega

theorem deletion_monotone {V : Type} [Fintype V] (F : Digraph V)
    {H K : Digraph V} (le : Included H K) : deletions F K ≤ deletions F H := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [lost,lost]
  have step := le x y
  split <;> split <;> grind

/-- `thm:delete` Exact thresholds for an arbitrary loopless demand matrix. -/
theorem deletion_iff (G : Matrix n) (h : Loopless G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ arrangement G k := by
  constructor
  · rintro ⟨H,ok,sub,cost⟩
    obtain ⟨p,le⟩ := fit_dominates ok sub
    have d := (deletion_monotone (deletionInput G) le).trans cost
    rw [fit_identity h] at d
    exact ⟨p,Nat.le_of_add_le_add_left d⟩
  · rintro ⟨p,hp⟩
    refine ⟨fit G p,fit_fitch G p,fit_sub G p,?_⟩
    rw [fit_identity h]
    exact Nat.add_le_add_left hp _

end FitchCompletion
