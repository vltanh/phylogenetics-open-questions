module

public import WickedForests.Law

set_option autoImplicit false

@[expose] public noncomputable section
namespace WickedForests
open Finset

private theorem delete_rate (s : Finset ℕ) {a : ℕ} (ha : a ∈ s) (x : ℝ) :
    sequenceMass (s.erase a) x =
      ∑ r ∈ s, ((a:ℝ)-r) * ((∏ u ∈ s.erase r, ((u:ℝ)-r))⁻¹ * Real.exp (r * (-x))) := by
  rw [← add_sum_erase _ _ ha]
  simp only [sub_self,zero_mul,zero_add,sequenceMass]
  apply sum_congr rfl
  intro r hr
  have ne : (a:ℝ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hr).1.symm)
  have ar := mem_erase.mpr ⟨(mem_erase.mp hr).1.symm,ha⟩
  rw [← mul_prod_erase _ _ ar, erase_right_comm (a:=a) (b:=r)]
  field_simp

theorem Proofs.sequence_initial (s : Finset ℕ) (hs : s.Nonempty) :
    sequenceMass s 0 = if s.card = 1 then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases e : s.card = 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      simp [sequenceMass]
    have many : 1 < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp many
    have eq : sequenceMass (s.erase a) 0 = sequenceMass (s.erase b) 0 := by
      rw [ih _ (erase_ssubset ha) ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩⟩,
        ih _ (erase_ssubset hb) ⟨a,mem_erase.mpr ⟨ne,ha⟩⟩,
        card_erase_of_mem ha,card_erase_of_mem hb]
    have z : ((a:ℝ)-b) * sequenceMass s 0 = 0 := by
      rw [← sub_eq_zero] at eq
      rw [delete_rate _ ha, delete_rate _ hb, ← sum_sub_distrib] at eq
      rw [sequenceMass,mul_sum]
      apply Eq.trans _ eq
      apply sum_congr rfl
      intro i _
      ring
    rw [ite_eq_right e]
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))

theorem Proofs.sequence_deriv (s : Finset ℕ) {a : ℕ} (ha : a ∈ s) (x : ℝ) :
    HasDerivAt (sequenceMass s) (sequenceMass (s.erase a) x - a*sequenceMass s x) x := by
  let d (r : ℕ) := (∏ u ∈ s.erase r, ((u:ℝ)-r))⁻¹
  have each (r : ℕ) (_ : r ∈ s) : HasDerivAt (fun z => d r * Real.exp (r*(-z)))
      (d r * (Real.exp (r*(-x)) * (-r))) x := by
    simpa using! ((((hasDerivAt_id' x).neg).const_mul (r:ℝ)).exp.const_mul (d r))
  have e : sequenceMass (s.erase a) x - a*sequenceMass s x =
      ∑ r ∈ s, d r * (Real.exp (r*(-x)) * (-r)) := by
    rw [delete_rate s ha,sequenceMass,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold d
    ring
  rw [e]
  exact HasDerivAt.fun_sum each

theorem Proofs.sequence_positive (s : Finset ℕ) (hs : s.Nonempty) (x : ℝ) (hx : 0 < x) :
    0 < sequenceMass s x := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases e : s.card = 1
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      simp [sequenceMass,Real.exp_pos]
    have many : 1 < s.card := by have := card_pos.mpr hs; omega
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp many
    let f (t : ℝ) := Real.exp (a*t) * sequenceMass s t
    have derivF (t : ℝ) :
        HasDerivAt f (Real.exp (a*t) * sequenceMass (s.erase a) t) t := by
      have g := (((hasDerivAt_id' t).const_mul (a:ℝ)).exp).fun_mul (Proofs.sequence_deriv s ha t)
      convert g using 1
      ring
    have mono : StrictMonoOn f (Set.Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      · exact fun t _ => (derivF t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(derivF t).deriv]
        exact mul_pos (Real.exp_pos _)
          (ih _ (erase_ssubset ha) ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩⟩ t ht.1)
    have lt := mono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
    simpa [f,Proofs.sequence_initial s hs,e,mul_pos_iff_of_pos_left (Real.exp_pos _)] using lt

theorem pairs_succ (a : ℕ) : pairs (a+1) = pairs a + a := by
  unfold pairs
  have h : (a+1)*a = a*(a-1)+2*a := by
    cases a <;> simp only [Nat.succ_sub_one,zero_mul]
    ring
  rw [Nat.add_sub_cancel,h]
  omega

theorem rates_unique (a b : ℕ) (hb : 1 ≤ b) : (rates a b).Nodup := by
  have strict : StrictMono (fun i => pairs (b+i)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [← Nat.add_assoc, pairs_succ]
    omega
  exact List.Nodup.map strict.injective List.nodup_range

theorem Proofs.finite_edge_value {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (a b : ℕ) (hb : 1 ≤ b) :
    (finiteTerm z a b).value p = sequenceMass (rates a b).toFinset x := by
  let R := rates a b
  have nd : R.Nodup := rates_unique a b hb
  have eq (r : ℕ) : R.toFinset.erase r = (R.erase r).toFinset := by
    ext i
    simp [nd.mem_erase_iff]
  rw [finiteTerm,Expr.total_value,sequenceMass,List.sum_toFinset _ nd,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [eq,List.prod_toFinset _ (nd.erase r)]
  simp only [Function.comp_apply,Expr.value,Expr.power_value,Rat.cast_inv,Rat.cast_intCast,
    survive,Real.exp_natCast_mul]
  simp only [Int.cast_list_prod,List.map_map,Function.comp_def,Int.cast_sub,Int.cast_natCast]
  rfl

theorem Proofs.finite_edge_positive {σ : Type} (z : Expr σ) (p : σ → ℝ)
    {x : ℝ} (survive : z.value p = Real.exp (-x)) (hx : 0 < x)
    (a b : ℕ) (hb : 1 ≤ b) : 0 < (finiteTerm z a b).value p := by
  rw [Proofs.finite_edge_value z p survive a b hb]
  apply Proofs.sequence_positive _ _ x hx
  refine ⟨pairs b,List.mem_toFinset.mpr (List.mem_map.mpr ⟨0,?_,rfl⟩)⟩
  simp

theorem factors_nonnegative (t u : Tree) (root : Bool) {length : Edge t → ℝ}
    (positive : ∀ s, 0 < length s) (r : Row t) (hr : r ∈ factors t root u) :
    0 ≤ r.2.value (fun s => Real.exp (-length s)) := by
  let x (s : Edge t) := Real.exp (-length s)
  induction u generalizing r root with
  | tip _ => simp [factors] at hr; simp [hr,Expr.value]
  | fork l g hl hg =>
    rw [factors] at hr
    obtain ⟨⟨⟨a,p⟩,w⟩,hw,hg'⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨⟨b,q⟩,v⟩,hv,hz'⟩ := List.mem_flatMap.mp hg'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hz'
    have left := hl false _ hw
    have right := hg false _ hv
    apply mul_nonneg (mul_nonneg left right)
    cases root with
    | true =>
      simp only [ite_true,Expr.value,Rat.cast_inv,Rat.cast_natCast]
      positivity
    | false =>
      simp only [Bool.false_eq_true,ite_false,List.mem_map] at hz
      obtain ⟨j,_,rfl⟩ := hz
      let m := l.mask ||| g.mask
      by_cases hs : m ∈ finiteEdges t
      · have e : (survival t m).value x = Real.exp (-length ⟨m,hs⟩) := by
          simp [survival,hs,Expr.value,x]
        exact (Proofs.finite_edge_positive _ _ e (positive _) (a+b) (j+1) (by omega)).le
      · have e : (survival t m).value x = Real.exp (-0) := by
          simp [survival,hs,Expr.value]
        change 0 ≤ (finiteTerm (survival t m) (a+b) (j+1)).value x
        rw [Proofs.finite_edge_value _ _ e _ _ (by omega)]
        have ne : (rates (a+b) (j+1)).toFinset.Nonempty := by
          refine ⟨pairs (j+1),List.mem_toFinset.mpr (List.mem_map.mpr ⟨0,?_,rfl⟩)⟩
          simp
        rw [Proofs.sequence_initial _ ne]
        split <;> norm_num

theorem Proofs.probability_rows (t g : Tree) (length : Edge t → ℝ) :
    probability t g length =
      ((factors t true t).map fun row =>
        (countAt g row.1.2:ℝ) * row.2.value (fun s => Real.exp (-length s))).sum := by
  simp [probability,law,Expr.total_value,List.map_map,Function.comp_def,Expr.value]

end WickedForests
