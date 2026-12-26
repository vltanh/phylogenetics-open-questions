module
public import TraceDistortion.Defs

/-! An integer difference gives a block of parallel matches. The converse charges each column to the equations it touches. -/
@[expose] public noncomputable section
namespace TraceDistortion
open Finset

variable {r m q : ℕ}

theorem grid_order (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    Ordered A.trace (grid t) ↔ ∀ i, StrictMono (t i) := by
  constructor
  · intro h i a b hab
    have g := h (finProdFinEquiv (i,a)) (finProdFinEquiv (i,b))
      (by simp only [System.trace,Equiv.symm_apply_apply]) (by simpa only [Fin.lt_def,finProdFinEquiv_apply_val,add_lt_add_iff_right] using hab)
    simpa only [grid,Equiv.symm_apply_apply] using g
  intro h x y
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [System.trace, grid, Equiv.symm_apply_apply]
  rintro rfl hab
  exact h i (by simpa only [Fin.lt_def,finProdFinEquiv_apply_val,add_lt_add_iff_right] using hab)

theorem grid_score (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    score A.trace (grid t) = ∑ e, ∑ h, A.hit t e h := by
  unfold score
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=m) (n:=q)),Fintype.sum_prod_type]
  simp only [System.trace,grid,System.hit,Equiv.symm_apply_apply]

theorem grid_total (A : System r m q) : total A.trace = (q:ℚ) * ∑ e, A.w e := by
  unfold total
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=m) (n:=q)),Fintype.sum_prod_type]
  simp only [System.trace,Equiv.symm_apply_apply]
  simp [Finset.mul_sum]

theorem block_completeness (A : System r m q) (x : Fin r → ℤ) :
    ∃ t, Ordered A.trace t ∧ score A.trace t = (q:ℚ) * A.value x := by
  let C := univ.sup (fun i => (x i).toNat)
  have hC (i) : x i ≤ (C:ℤ) := by
    have : (x i).toNat ≤ C := le_sup (f := fun j => (x j).toNat) (mem_univ i)
    omega
  let u : Fin r → Fin (2*q) → ℕ := fun i h => ((C:ℤ) - x i).toNat + h.val
  refine ⟨grid u,(grid_order A _).mpr (fun i a b h => Nat.add_lt_add_left h _),?_⟩
  rw [grid_score,System.value,mul_sum]
  apply sum_congr rfl
  intro e _
  have hh (h : Fin q) : A.hit u e h = A.pay x e := by
    have hl := hC (A.u e)
    have hr := hC (A.v e)
    unfold System.hit System.pay
    simp only [u,blockPos]
    congr 1
    apply propext
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hl),Int.toNat_of_nonneg (sub_nonneg.mpr hr)]
    omega
  simp [hh]

private def cols (t : Fin r → Fin (2*q) → ℕ) (i : Fin r) := univ.image (t i)

private def touch (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) (e : Fin m) :=
  cols t (A.u e) ∪ cols t (A.v e)

private def colWeight (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) (e : Fin m)
    (c : ℕ) :=
  ∑ h ∈ univ.filter (fun h => t (A.u e) (blockPos (A.a e) (A.ha e) h) = c), A.hit t e h

private def overwriteCol (t : Fin r → Fin (2*q) → ℕ) (x : Fin r → Fin (2*q))
    (c : ℕ) (i : Fin r) : Fin (2*q) :=
  if h : ∃ j, t i j = c then h.choose else x i

private theorem col_pay (A : System r m q) (t : Fin r → Fin (2*q) → ℕ)
    (ht : ∀ i, StrictMono (t i)) (x : Fin r → Fin (2*q)) (e : Fin m) (c : ℕ) :
    colWeight A t e c + (if c ∈ touch A t e then 0 else A.pay (fun i => (x i).val) e) ≤
      A.pay (fun i => (overwriteCol t x c i).val) e := by
  have val (i j) (h : t i j = c) : overwriteCol t x c i = j := by
    have he : ∃ k, t i k = c := ⟨j,h⟩
    rw [overwriteCol,dite_eq_left he]
    exact (ht i).injective (he.choose_spec.trans h.symm)
  have stay (i) (h : c ∉ cols t i) : overwriteCol t x c i = x i := by
    rw [overwriteCol,dite_eq_right]
    simpa [cols] using h
  by_cases h : c ∈ touch A t e
  · rw [ite_eq_left h,add_zero]
    unfold colWeight
    have nn : 0 ≤ A.pay (fun i => (overwriteCol t x c i).val) e := by
      unfold System.pay
      split <;> first | exact (A.pos e).le | exact le_rfl
    by_cases ha : ∃ k, t (A.u e) (blockPos (A.a e) (A.ha e) k) = c
    · obtain ⟨k,hk⟩ := ha
      rw [sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _,hk⟩)]
      · unfold System.hit
        split
        next he =>
          simp only [System.pay]
          simp only [val _ _ hk,val _ _ (he.symm.trans hk)]
          rw [ite_eq_left]
          simp only [blockPos]
          omega
        exact nn
      intro j hj hjk
      have he := (ht _).injective ((mem_filter.mp hj).2.trans hk.symm)
      exact False.elim (hjk (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))))
    rw [Finset.filter_eq_empty_iff.mpr (fun k _ hh => ha ⟨k,hh⟩),sum_empty]
    exact nn
  rw [ite_eq_right h]
  simp only [touch,mem_union,not_or] at h
  simp only [colWeight,System.pay]
  simp only [stay _ h.1, stay _ h.2]
  rw [Finset.filter_eq_empty_iff.mpr
    (fun k _ hh => h.1 (mem_image.mpr ⟨_,mem_univ _,hh⟩)),sum_empty,zero_add]

theorem block_soundness (A : System r m q) (hq : 0 < q) (l : Labels (r*(2*q)))
    (hl : Ordered A.trace l) :
    ∃ x : Fin r → Fin (2*q), score A.trace l ≤ 4 * q * A.value (fun i => (x i).val) := by
  let t : Fin r → Fin (2*q) → ℕ := fun i j => l (finProdFinEquiv (i,j))
  have he : l = grid t := by funext z; simp only [grid,t,Prod.mk.eta,Equiv.apply_symm_apply]
  rw [he] at hl ⊢
  have ht := (grid_order A t).mp hl
  let P (x : Fin r → Fin (2*q)) := A.value (fun i => (x i).val)
  have hn : Nonempty (Fin r → Fin (2*q)) := ⟨fun _ => ⟨0,by omega⟩⟩
  obtain ⟨x,_,hx⟩ := univ.exists_max_image P univ_nonempty
  let g := A.pay (fun i => ((x i).val : ℤ))
  have localBound (c : ℕ) :
      ∑ e, colWeight A t e c ≤ ∑ e, (if c ∈ touch A t e then g e else 0) := by
    have low := sum_le_sum (s := univ) (fun e _ => col_pay A t ht x e c)
    rw [sum_add_distrib] at low
    have high : P (overwriteCol t x c) ≤ P x := hx _ (mem_univ _)
    have split : P x = (∑ e, if c ∈ touch A t e then g e else 0) +
        ∑ e, if c ∈ touch A t e then 0 else g e := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      change g e = _
      split <;> simp
    rw [split] at high
    exact le_of_add_le_add_right (low.trans high)
  let C := univ.image (grid t)
  have each (e : Fin m) : (∑ c ∈ C, colWeight A t e c) = ∑ h, A.hit t e h := by
    unfold colWeight
    apply sum_fiberwise_of_maps_to
    intro h _
    exact mem_image.mpr ⟨finProdFinEquiv (A.u e,blockPos (A.a e) (A.ha e) h),
      mem_univ _,by simp only [grid,Equiv.symm_apply_apply]⟩
  refine ⟨x,?_⟩
  rw [grid_score]
  calc
    _ = ∑ c ∈ C, ∑ e, colWeight A t e c := by rw [sum_comm (s := C)]; simp_rw [each]
    _ ≤ ∑ c ∈ C, ∑ e, (if c ∈ touch A t e then g e else 0) :=
      sum_le_sum (fun c _ => localBound c)
    _ ≤ _ := by
      rw [sum_comm,System.value,mul_sum]
      apply sum_le_sum
      intro e _
      rw [sum_ite_mem,sum_const,nsmul_eq_mul]
      have hb : (C ∩ touch A t e).card ≤ 4*q := by
        apply le_trans (card_le_card inter_subset_right)
        unfold touch cols
        apply le_trans (card_union_le _ _)
        apply le_trans (Nat.add_le_add card_image_le card_image_le)
        simp; omega
      have hg : 0 ≤ g e := by
        unfold g System.pay
        split <;> first | exact (A.pos e).le | exact le_rfl
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hg

theorem transfer_gap (A : System r m q) (hq : 0 < q) (c s : ℚ) :
    ((∃ x, c ≤ A.value x) → ∃ l, Ordered A.trace l ∧ q*c ≤ score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → ∀ l, Ordered A.trace l → score A.trace l ≤ 4*q*s) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨l,hl,h⟩ := block_completeness A x
    exact ⟨l,hl,(mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg q)).trans h.ge⟩
  intro h l hl
  obtain ⟨x,hx⟩ := block_soundness A hq l hl
  exact hx.trans (mul_le_mul_of_nonneg_left (h _) (by positivity))

theorem block_compatible (A : System r m q)
    (h : ∀ e f, A.u e = A.u f → A.v e = A.v f → A.a e = A.a f ∧ A.b e = A.b f) :
    Compatible A.trace := by
  intro p z
  obtain ⟨⟨e,i⟩,rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨f,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  simp only [System.trace,Equiv.symm_apply_apply]
  intro hu hv
  obtain ⟨ha,hb⟩ := h e f hu hv
  simp only [Fin.lt_def,finProdFinEquiv_apply_val,blockPos,hu,hv,ha,hb,
    add_lt_add_iff_right,add_lt_add_iff_left]

theorem mode_loss {D : Type} [Fintype D] [DecidableEq D] (mass : D → ℚ) (hn : ∀ d, 0 ≤ mass d)
    (mode : D) (hm : ∀ d, mass d ≤ mass mode) (z : D) :
    2*mass z - (∑ d, mass d) ≤ if z = mode then mass mode else 0 := by
  classical
  by_cases h : z = mode
  · subst z
    rw [ite_eq_left rfl]
    linarith [single_le_sum (s:=univ) (f:=mass) (fun i _ => hn i) (mem_univ mode)]
  have g := sum_le_sum_of_subset_of_nonneg (subset_univ ({z,mode} : Finset D))
    (fun i _ _ => hn i)
  rw [sum_pair h] at g
  rw [ite_eq_right h]
  linarith [hm z]

theorem gap_separation (A : System r m q) (hq : 0 < q) (c s ρ : ℚ)
    (hρ : 0 < ρ) (gap' : 4*s < ρ*c) (l : Labels (r*(2*q))) (hl : Ordered A.trace l)
    (apx : ∀ t, Ordered A.trace t → ρ * score A.trace t ≤ score A.trace l) :
    ((∃ x, c ≤ A.value x) → 4*q*s < score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → score A.trace l ≤ 4*q*s) := by
  obtain ⟨yes,no⟩ := transfer_gap A hq c s
  refine ⟨fun h => ?_,fun h => no h _ hl⟩
  obtain ⟨t,ht,good⟩ := yes h
  apply lt_of_lt_of_le _ (apx t ht)
  linarith only [mul_le_mul_of_nonneg_left good hρ.le,
    mul_lt_mul_of_pos_left gap' (show 0 < (q:ℚ) by positivity)]

end TraceDistortion
