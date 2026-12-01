module
public import LogDetRate.Defs
public import LogDetRate.Concentration

public noncomputable section
namespace LogDetRate
open scoped BigOperators
variable {E : Type} [Fintype E]

theorem score_nj {V : Type} [Fintype V] (d : V → V → E → ℝ) (i j : V) (x : E → ℝ) :
    score (njScore d i j) x = (Fintype.card V - 2 : ℝ)*score (d i j) x -
      ∑ k, score (d i k) x - ∑ k, score (d j k) x := by
  unfold score njScore
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

theorem score_reduced {V : Type} (d : V → V → E → ℝ) (i j k : V) (x : E → ℝ) :
    score (reduced d i j k) x = (score (d i k) x + score (d j k) x - score (d i j) x)/2 := by
  unfold score reduced
  simp_rw [show ∀ a b c z : ℝ, (a+b-c)/2*z = (a*z+b*z-c*z)/2 by intros; ring]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem movement (c x y : E → ℝ) (r : ℝ) (h : ∀ e, |y e - x e| ≤ r) :
    |score c y - score c x| ≤ r * size c := by
  unfold score size
  simp only [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro e he
  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h e) (abs_nonneg _)

theorem trace_stable {S : Type} (c : S → E → ℝ) (x y : E → ℝ) (r : ℝ)
    (hgap : ∀ s, r * size (c s) < score (c s) x)
    (h : ∀ e, |y e - x e| ≤ r) : follows c y := by
  intro s
  have a := (abs_le.mp (movement (c s) x y r h)).1
  linarith [hgap s]

theorem guard_sharp (c x : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ y : E → ℝ, (∀ e, |y e - x e| ≤ r) ∧ score c y = score c x - r * size c := by
  let y := fun e => if 0 ≤ c e then x e-r else x e+r
  refine ⟨y, ?_, ?_⟩
  · intro e; dsimp [y]; split <;> simp [abs_of_nonneg hr]
  · unfold score size
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro e he; dsimp [y]
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem radius_iff {S : Type} (c : S → E → ℝ) (x : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ y : E → ℝ, (∀ e, |y e - x e| ≤ r) → follows c y) ↔
      ∀ s, r * size (c s) < score (c s) x := by
  constructor
  · intro h s
    obtain ⟨y, hy, he⟩ := guard_sharp (c s) x r hr
    have hs := h y hy s; rw [he] at hs; linarith
  · intro h y hy; exact trace_stable c x y r h hy

theorem log_stability (z w r : ℝ) (hz : 0 < z) (hr : 0 < r)
    (h : |w-z| < z * (1-Real.exp (-r))) :
    0 < w ∧ |rawLogDet w - rawLogDet z| < r := by
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  have hlow : z * Real.exp (-r) < w := by linarith
  have hw : 0 < w := lt_trans (mul_pos hz (Real.exp_pos _)) hlow
  have expBound : 2 - Real.exp (-r) ≤ Real.exp r := by
    have a := Real.add_one_le_exp r
    have b := Real.add_one_le_exp (-r)
    linarith
  have hupper : w < z * Real.exp r := by
    apply lt_of_lt_of_le (b := z*(2-Real.exp (-r))) (by linarith)
    exact mul_le_mul_of_nonneg_left expBound hz.le
  have a := Real.log_lt_log (mul_pos hz (Real.exp_pos _)) hlow
  have b := Real.log_lt_log hw hupper
  rw [Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp] at a b
  refine ⟨hw, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> unfold rawLogDet <;> linarith

variable {A : Type} [Fintype A]

theorem type_normalization [DecidableEq A] (p : A → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ c ∈ Finset.piAntidiag Finset.univ n, typeMass p c = 1 := by
  classical
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset A) p n
  simpa only [hp, one_pow, typeMass] using h.symm

theorem change_of_law (p : A → ℝ) (n : ℕ) (hn : 0 < n) (c : A → ℕ) :
    typeMass p c = typeMass (empirical n c) c * typeRatio p n c := by
  unfold typeMass typeRatio
  rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
  apply Finset.prod_congr rfl; intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · have he : empirical n c i ≠ 0 := by unfold empirical; positivity
    rw [← mul_pow, mul_div_cancel₀ _ he]

/-- The likelihood c^t/t! is maximal at t=c (with a possible tie at c-1). -/
theorem poisson_mode (c t : ℕ) :
    ((c : ℝ)^t / (t.factorial : ℝ)) ≤ ((c : ℝ)^c / (c.factorial : ℝ)) := by
  let w := fun t : ℕ => (c : ℝ)^t / (t.factorial : ℝ)
  have stepEq (j : ℕ) : w (j+1) * (j+1 : ℝ) = w j * c := by
    dsimp [w]; rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have pos (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  change w t ≤ w c
  rcases le_total t c with h|h
  · have mono : MonotoneOn w (Set.Iic c) := monotoneOn_of_le_succ (Set.ordConnected_Iic) (by
      intro j _ _ hj
      change j+1 ≤ c at hj
      change w j ≤ w (j+1)
      apply le_of_mul_le_mul_right (a := (j+1 : ℝ)) _ (by positivity)
      rw [stepEq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (pos j))
    exact mono h (show c ≤ c from le_rfl) h
  · induction t, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right (a := (j+1 : ℝ)) _ (by positivity)
      rw [stepEq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hj) (pos j)

theorem empirical_factor (n : ℕ) (c d : A → ℕ) (hd : ∑ i, d i = n) :
    typeMass (empirical n c) d = (n.factorial : ℝ)/(n : ℝ)^n *
      ∏ i, ((c i : ℝ)^(d i) / ((d i).factorial : ℝ)) := by
  classical
  have hm : (∏ i, ((d i).factorial : ℝ)) * (Nat.multinomial Finset.univ d : ℝ)
        = (n.factorial : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ d).trans (congrArg Nat.factorial hd)
  have h0 : (∏ i, ((d i).factorial : ℝ)) ≠ 0 := by positivity
  simp only [typeMass, empirical, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  rw [← hm]; field_simp

theorem modal_type (n : ℕ) (c d : A → ℕ) (hc : ∑ i, c i = n) (hd : ∑ i, d i = n) :
    typeMass (empirical n c) d ≤ typeMass (empirical n c) c := by
  rw [empirical_factor n c d hd, empirical_factor n c c hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (by intros; positivity)
  intro i hi; exact poisson_mode (c i) (d i)

theorem type_bounds [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) (hn : 0 < n)
    (c : A → ℕ) (hc : c ∈ Finset.piAntidiag Finset.univ n) :
    let T := (Finset.piAntidiag (Finset.univ : Finset A) n).card
    typeRatio p n c / T ≤ typeMass p c ∧ typeMass p c ≤ typeRatio p n c := by
  classical
  let ts := Finset.piAntidiag (Finset.univ : Finset A) n
  let q := empirical n c
  have hc' := (Finset.mem_piAntidiag.mp hc).1
  have hq : ∑ i, q i = 1 := by
    dsimp [q,empirical]; rw [← Finset.sum_div, ← Nat.cast_sum, hc', div_self (by positivity)]
  have hsum := type_normalization q hq n
  have pos (e : A → ℕ) : 0 ≤ typeMass q e := by dsimp [typeMass,q,empirical]; positivity
  have hw : typeMass q c ≤ 1 := (Finset.single_le_sum (fun d _ => pos d) hc).trans_eq hsum
  have allLe : ∀ d ∈ ts, typeMass q d ≤ typeMass q c := by
    intro d hd; exact modal_type n c d hc' (Finset.mem_piAntidiag.mp hd).1
  have lower := Finset.sum_le_card_nsmul ts (typeMass q) (typeMass q c) allLe
  change ∑ d ∈ ts, typeMass q d = 1 at hsum
  rw [hsum, nsmul_eq_mul] at lower
  have htNat : 0 < ts.card := Finset.card_pos.mpr ⟨c, hc⟩
  have ht : 0 < (ts.card : ℝ) := by exact_mod_cast htNat
  have hr : 0 ≤ typeRatio p n c := by unfold typeRatio; exact Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hp i) (by unfold empirical; positivity)) _
  change typeRatio p n c / ts.card ≤ _ ∧ _ ≤ _
  rw [change_of_law p n hn c]; change _ ≤ typeMass q c * _ ∧ typeMass q c * _ ≤ _
  constructor
  · apply (div_le_iff₀ ht).mpr
    calc
      typeRatio p n c = 1 * typeRatio p n c := (one_mul _).symm
      _ ≤ (ts.card * typeMass q c) * typeRatio p n c := mul_le_mul_of_nonneg_right lower hr
      _ = _ := by ring
  · simpa using mul_le_mul_of_nonneg_right hw hr

theorem error_bounds [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) (hn : 0 < n)
    (bad : Finset (A → ℕ)) (hb : bad ⊆ Finset.piAntidiag Finset.univ n)
    (winner : A → ℕ) (hw : winner ∈ bad)
    (best : ∀ c ∈ bad, typeRatio p n c ≤ typeRatio p n winner) :
    let T := (Finset.piAntidiag (Finset.univ : Finset A) n).card
    typeRatio p n winner / T ≤ ∑ c ∈ bad, typeMass p c ∧
      ∑ c ∈ bad, typeMass p c ≤ bad.card * typeRatio p n winner := by
  constructor
  · exact (type_bounds p hp n hn winner (hb hw)).1.trans
      (Finset.single_le_sum (f := typeMass p) (by intro i hi; unfold typeMass; exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => pow_nonneg (hp a) _)) hw)
  · simpa using Finset.sum_le_card_nsmul bad (typeMass p) (typeRatio p n winner)
      fun c hc => (type_bounds p hp n hn c (hb hc)).2.trans (best c hc)

theorem raw_pendant (x : E → ℝ) (c : E → ℝ) (hc : ∑ e, c e = 0) (a b : ℝ) :
    score c (fun e => a*x e + b) = a*score c x := by
  unfold score; simp_rw [mul_add, mul_left_comm _ a, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hc, zero_mul, add_zero, Finset.mul_sum]

theorem row_pendant {V : Type} [Fintype V] [DecidableEq V] (u : V → ℝ) (i : V) :
    ∑ j, (if i = j then 0 else u i + u j) =
      (Fintype.card V - 2 : ℝ)*u i + ∑ j, u j := by
  have loc : ∀ j, (if i = j then 0 else u i + u j) =
      u i + u j - (if j = i then 2*u i else 0) := by intro j; by_cases h : j=i <;> simp [h, Ne.symm, two_mul]
  simp [loc, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

theorem nj_pendant {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (u : V → ℝ)
    (i j : V) (hij : i ≠ j) :
    let h := fun i j => if i=j then (0 : ℝ) else u i + u j
    (Fintype.card V - 2 : ℝ)*(d i j + h i j) - ∑ k, (d i k + h i k) - ∑ k, (d j k + h j k)
      = ((Fintype.card V - 2 : ℝ)*d i j - ∑ k, d i k - ∑ k, d j k) - 2*∑ k, u k := by
  dsimp; simp only [if_neg hij, Finset.sum_add_distrib, row_pendant]; ring

theorem merge_pendant (a b c u v w : ℝ) :
    ((a+u+w)+(b+v+w)-(c+u+v))/2 = (a+b-c)/2+w := by ring

theorem signed_mean {k : ℕ} (F : Matrix (Fin k) (Fin k) ℝ) :
    (∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, F (σ i) (τ i)) = (k.factorial : ℝ) * F.det := by
  have one (τ : Equiv.Perm (Fin k)) :
      (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, F (σ i) (τ i)) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * F.det := by
    simpa [Matrix.det_apply', Matrix.submatrix_apply] using Matrix.det_permute' τ F
  have sq (τ : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h|h <;> rw [h] <;> norm_num
  simp [one, ← mul_assoc, sq, Fintype.card_perm]

theorem kernel_expansion {k : ℕ} (x y : Fin k → Fin k) :
    signedKernel x y =
      ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, (if x i = σ i ∧ y i = τ i then (1 : ℝ) else 0) := by
  classical
  unfold signedKernel
  rw [mul_comm]
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro τ _
  rw [mul_assoc, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro σ _
  rw [mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
  apply Finset.prod_congr rfl; intro i _
  by_cases hx : x i = σ i <;> by_cases hy : y i = τ i <;> simp [hx, hy]

theorem ordered_kernel {n k : ℕ} (x y : Fin n → Fin k) :
    (∑ e : Fin k → Fin n, signedKernel (x ∘ e) (y ∘ e)) =
      (k.factorial : ℝ) * (Matrix.of (fun a b => ∑ j : Fin n,
        if x j = a ∧ y j = b then (1 : ℝ) else 0)).det := by
  classical
  rw [← signed_mean]
  simp_rw [kernel_expansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro τ _
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ _
  rw [← Finset.mul_sum]; congr 1
  exact (Fintype.prod_sum (fun i j => if x j = σ i ∧ y j = τ i then (1 : ℝ) else 0)).symm

theorem kernel_noninjective {k n : ℕ} (x y : Fin n → Fin k) (e : Fin k → Fin n)
    (he : ¬Function.Injective e) : signedKernel (x ∘ e) (y ∘ e) = 0 := by
  classical
  unfold Function.Injective at he; push_neg at he
  obtain ⟨i,j,hij,ne⟩ := he
  unfold signedKernel
  rw [Matrix.det_zero_of_column_eq ne (by intro a; simp [hij]), zero_mul]

/-- The average over injections uses ordered draws without replacement. -/
theorem signed_sample {n k : ℕ} (hn : k ≤ n) (hk : 0 < k) (x y : Fin n → Fin k) :
    injectiveAverage n k (fun e => signedKernel (x ∘ e) (y ∘ e)) =
      (k.factorial : ℝ) * adjusted n k (sampleTable x y).det := by
  classical
  let f := fun e : Fin k → Fin n => signedKernel (x ∘ e) (y ∘ e)
  have hn0 : 0 < n := hk.trans_le hn
  have bad : (∑ e : {e : Fin k → Fin n // ¬ Function.Injective e}, f e) = 0 :=
    Finset.sum_eq_zero fun e _ => kernel_noninjective x y e e.property
  have all := Fintype.sum_subtype_add_sum_subtype Function.Injective f
  rw [bad, add_zero] at all
  have reindex := (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)).sum_comp
    (fun e : Fin k ↪ Fin n => f e)
  have hs : (∑ e : Fin k ↪ Fin n, f e) = ∑ e : Fin k → Fin n, f e := reindex.symm.trans all
  unfold injectiveAverage
  change (∑ e : Fin k ↪ Fin n, f e) / _ = _
  rw [hs]
  dsimp only [f]; rw [ordered_kernel]
  let M := Matrix.of (fun a b => ∑ j : Fin n, if x j = a ∧ y j = b then (1 : ℝ) else 0)
  have eq : sampleTable x y = (n : ℝ)⁻¹ • M := by ext a b; simp [sampleTable, M, div_eq_mul_inv, mul_comm]
  rw [eq, Matrix.det_smul, Fintype.card_fin]
  dsimp only [adjusted, M]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (n.descFactorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  field_simp
  rw [mul_assoc, ← mul_pow]; simp [hn']

private theorem kernel_population_mean {k : ℕ} (x y : A → Fin k) (p : A → ℝ) :
    finiteMean (sampleWeight p) (fun v : Fin k → A => signedKernel (x ∘ v) (y ∘ v)) =
      (k.factorial : ℝ)*(joint x y p).det := by
  classical
  have hprod (σ τ : Equiv.Perm (Fin k)) :
      finiteMean (sampleWeight p) (fun v : Fin k → A =>
        ∏ i, if x (v i)=σ i ∧ y (v i)=τ i then (1:ℝ) else 0) =
      ∏ i, joint x y p (σ i) (τ i) := by
    unfold finiteMean sampleWeight
    change (∑ v : Fin k → A, (∏ i, p (v i))*
      (∏ i, if x (v i)=σ i ∧ y (v i)=τ i then (1:ℝ) else 0)) = _
    simp_rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ i : Fin k, ∑ a : A, p a*(if x a=σ i ∧ y a=τ i then (1:ℝ) else 0) :=
        (Fintype.prod_sum (fun (i : Fin k) (a : A) => p a*(if x a=σ i ∧ y a=τ i then (1:ℝ) else 0))).symm
      _ = _ := by
        unfold joint
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro a ha
        split_ifs <;> simp
  calc
    _ = finiteMean (sampleWeight p) (fun v : Fin k → A =>
        ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ):ℝ)*
          ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ):ℝ)*
            ∏ i, if x (v i)=σ i ∧ y (v i)=τ i then (1:ℝ) else 0) := by
      apply congrArg (finiteMean (sampleWeight p))
      funext v
      exact kernel_expansion (x ∘ v) (y ∘ v)
    _ = ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ):ℝ)*
        ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ):ℝ)*
          ∏ i, joint x y p (σ i) (τ i) := by
      rw [finiteMean_sum]
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [finiteMean_const_mul, finiteMean_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [finiteMean_const_mul, hprod]
    _ = _ := signed_mean _

/-- Finite multinomial law for a pair of observed states, including singular
empirical tables. The bound follows by randomizing the order of independent blocks. -/
theorem signed_tail [DecidableEq A] {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (x y : A → Fin k) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (t : ℝ) (ht : 0 < t) :
    massOf n p (fun c => t ≤ |(k.factorial : ℝ) *
      (adjusted n k (joint x y (empirical n c)).det - (joint x y p).det)|) ≤
      2*Real.exp (-(n/k : ℕ) * t^2 / 2) := by
  classical
  let H := fun v : Fin k → A => signedKernel (x ∘ v) (y ∘ v)
  have hpop : finiteMean (sampleWeight p) H = (k.factorial : ℝ)*(joint x y p).det :=
    kernel_population_mean x y p
  have hs (s : Fin n → A) : uStatistic n k H s = (k.factorial : ℝ)*
      adjusted n k (joint x y (empirical n (fun a => countVector s a))).det := by
    rw [empirical_joint_count]
    simpa only [uStatistic, H, Function.comp_def] using signed_sample hn hk (x ∘ s) (y ∘ s)
  have htail := bounded_uStatistic_tail p hp hp1 hk hn H
    (fun v => signedKernel_mem_Icc (x ∘ v) (y ∘ v)) t ht
  rw [massOf_eq_ordered]
  calc
    _ = finiteMean (sampleWeight p) (fun s : Fin n → A =>
        if t ≤ |uStatistic n k H s-finiteMean (sampleWeight p) H| then 1 else 0) := by
      apply congrArg (finiteMean (sampleWeight p))
      funext s
      apply congrArg (fun z : ℝ => if t ≤ |z| then (1:ℝ) else 0)
      rw [hs, hpop]
      ring
    _ ≤ _ := htail

theorem mass_union [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ)
    (bad : (A → ℕ) → Prop) (fail : E → (A → ℕ) → Prop)
    (cover : ∀ v, bad v → ∃ e, fail e v) :
    massOf n p bad ≤ ∑ e, massOf n p (fail e) := by
  classical
  unfold massOf
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro v hv
  have hw : 0 ≤ typeMass p v :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hp i) _)
  by_cases h : bad v
  · obtain ⟨e, he⟩ := cover v h
    simp only [if_pos h]
    apply le_trans (b := if fail e v then typeMass p v else 0) (by simp [he])
    exact Finset.single_le_sum (f := fun j => if fail j v then typeMass p v else 0)
      (fun j _ => by split <;> positivity) (Finset.mem_univ e)
  · simp only [if_neg h]; apply Finset.sum_nonneg; intro e he; split <;> positivity

theorem rate_bound [DecidableEq E] [DecidableEq A] {S : Type} {n k : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (x y : E → A → Fin k)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (c : S → E → ℝ) (shift : ∀ s, ∑ e, c s e = 0) (z r : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hdet : ∀ e, z ≤ (joint (x e) (y e) p).det)
    (gap : ∀ s, r * size (c s) < score (c s) (fun e => rawLogDet (joint (x e) (y e) p).det)) :
    massOf n p (fun v => ¬ ((∀ e, 0 < (joint (x e) (y e) (empirical n v)).det) ∧
      follows c (fun e => rawLogDet (joint (x e) (y e) (empirical n v)).det))) ≤
      2*Fintype.card E * Real.exp (-(n/k : ℕ) * ((k.factorial : ℝ)*z*(1-Real.exp (-r)))^2/2) := by
  classical
  let a : ℝ := (n : ℝ)^k / (n.descFactorial k : ℝ)
  have hnf : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hn
  have hnp : 0 < n := lt_of_lt_of_le hk hn
  have ha : 0 < a := by dsimp [a]; positivity
  let t : ℝ := (k.factorial : ℝ)*z*(1-Real.exp (-r))
  have hexp : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : 0 < t := by dsimp [t]; positivity
  let detP := fun e => (joint (x e) (y e) p).det
  let obs := fun (v : A → ℕ) e => (joint (x e) (y e) (empirical n v)).det
  let bad := fun v => ¬ ((∀ e, 0 < obs v e) ∧ follows c (fun e => rawLogDet (obs v e)))
  let fail := fun e v => t ≤ |(k.factorial : ℝ) * (a*obs v e - detP e)|
  have cover (v : A → ℕ) (h : bad v) : ∃ e, fail e v := by
    by_contra! no
    have good (e : E) : 0 < a*obs v e ∧ |rawLogDet (a*obs v e)-rawLogDet (detP e)| < r := by
      apply log_stability _ _ r (lt_of_lt_of_le hz (hdet e)) hr
      have hsmall : |a*obs v e - detP e| < z*(1-Real.exp (-r)) := by
        have hf := lt_of_not_ge (no e)
        change |(k.factorial : ℝ)*(a*obs v e-detP e)| < (k.factorial : ℝ)*z*(1-Real.exp (-r)) at hf
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)), mul_assoc] at hf
        exact lt_of_mul_lt_mul_left hf (by positivity)
      exact hsmall.trans_le (mul_le_mul_of_nonneg_right (hdet e) hexp.le)
    have pos (e : E) : 0 < obs v e := pos_of_mul_pos_right (good e).1 ha.le
    apply h; refine ⟨pos, ?_⟩
    have path := trace_stable c (fun e => rawLogDet (detP e)) (fun e => rawLogDet (a*obs v e))
      r gap (fun e => (good e).2.le)
    intro s; have hs := path s
    have eq : (fun e => rawLogDet (a*obs v e)) = fun e => 1*rawLogDet (obs v e) - Real.log a := by
      funext e; simp [rawLogDet, Real.log_mul ha.ne' (pos e).ne']; ring
    rw [eq] at hs
    change 0 < score (c s) (fun e => 1*rawLogDet (obs v e) + (-Real.log a)) at hs
    rw [raw_pendant _ _ (shift s), one_mul] at hs
    exact hs
  refine (mass_union p hp n bad fail cover).trans ?_
  have ht' := Finset.sum_le_card_nsmul Finset.univ (fun e => massOf n p (fail e))
    (2*Real.exp (-(n/k : ℕ)*t^2/2)) fun e _ => signed_tail hk hn (x e) (y e) p hp hp1 t ht
  simpa [t, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using ht'

theorem observed_certificate [DecidableEq A] {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (x y : E → A → Fin k) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ε α : ℝ) (hε : 0 < ε)
    (budget : 2*Fintype.card E * Real.exp (-(n/k : ℕ) * ((k.factorial : ℝ)*ε)^2/2) ≤ α) :
    let truth := fun e => (joint (x e) (y e) p).det
    let obs := fun v e => adjusted n k (joint (x e) (y e) (empirical n v)).det
    massOf n p (fun v => ∃ (r : ℝ) (C : Finset (E → ℝ)), 0 < r ∧
      (∀ e, 0 < obs v e ∧ ε < obs v e * (1-Real.exp (-r))) ∧
      (∀ c ∈ C, r*size c < score c (fun e => rawLogDet (obs v e))) ∧
      ¬((∀ e, 0 < truth e) ∧ ∀ c ∈ C, 0 < score c (fun e => rawLogDet (truth e)))) ≤ α := by
  classical
  dsimp only
  let truth := fun e => (joint (x e) (y e) p).det
  let obs := fun v e => adjusted n k (joint (x e) (y e) (empirical n v)).det
  let fail := fun e v => (k.factorial : ℝ)*ε ≤ |(k.factorial : ℝ)*(obs v e-truth e)|
  apply le_trans (b := ∑ e, massOf n p (fail e))
  · apply mass_union p hp
    intro v ⟨r, C, hr, hobs, hgap, wrong⟩
    by_contra! no
    have good (e : E) : 0 < truth e ∧ |rawLogDet (truth e)-rawLogDet (obs v e)| < r := by
      apply log_stability _ _ _ (hobs e).1 hr
      have he := lt_of_not_ge (no e)
      change |(k.factorial : ℝ)*(obs v e-truth e)| < (k.factorial : ℝ)*ε at he
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))] at he
      rw [abs_sub_comm]; exact (lt_of_mul_lt_mul_left he (by positivity)).trans (hobs e).2
    apply wrong; refine ⟨fun e => (good e).1, ?_⟩
    intro c hc
    have hm := (abs_le.mp (movement c _ _ r (fun e => (good e).2.le))).1
    linarith [hgap c hc]
  · refine le_trans ?_ budget
    have val := Finset.sum_le_card_nsmul Finset.univ (fun e => massOf n p (fail e))
      (2*Real.exp (-(n/k : ℕ)*((k.factorial : ℝ)*ε)^2/2)) fun e _ =>
        signed_tail hk hn (x e) (y e) p hp hp1 _ (mul_pos (by positivity) hε)
    simpa [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using val

theorem quartet_correlations (η b : ℝ) (hη : 0 < η) (hη' : η < 1) (hb : 0 < b) :
    let small := ((1-η)*b)/4
    let big := ((1-η)*b+η)/4
    0 < small ∧ small < big ∧ 2*rawLogDet big < 2*rawLogDet small := by
  dsimp
  have h : 0 < (1-η)*b/4 := by positivity
  have lt : (1-η)*b/4 < ((1-η)*b+η)/4 := by linarith
  refine ⟨h, lt, ?_⟩
  unfold rawLogDet; linarith [Real.log_lt_log h lt]

theorem common_component {Ω T : Type} [Fintype Ω] [DecidableEq T] (a b : T) (hab : a ≠ b)
    (est : Ω → T) (w p q : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, w i ≤ p i) (h2 : ∀ i, w i ≤ q i) :
    (∑ i, w i)/2 ≤ max (∑ i, if est i = a then 0 else p i)
      (∑ i, if est i = b then 0 else q i) := by
  have hsum : ∑ i, w i ≤ (∑ i, if est i = a then 0 else p i) +
      (∑ i, if est i = b then 0 else q i) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i _
    by_cases ha : est i = a
    · have hb : est i ≠ b := ha ▸ hab
      simp [ha,hb,hab,h2]
    · by_cases hb : est i = b
      · simp [hb,ha,Ne.symm hab,h1]
      · simp [ha,hb]; linarith [hw i,h1 i,h2 i]
  linarith only [hsum, le_max_left (∑ i, if est i = a then 0 else p i) (∑ i, if est i = b then 0 else q i),
    le_max_right (∑ i, if est i = a then 0 else p i) (∑ i, if est i = b then 0 else q i)]

theorem common_iid {Ω : Type} [Fintype Ω] (n : ℕ) (p b : Ω → ℝ) (η : ℝ)
    (hη : η ≤ 1) (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, b i = 1)
    (h : ∀ i, (1-η)*b i ≤ p i) :
    (∀ v : Fin n → Ω, (∏ j, (1-η)*b (v j)) ≤ ∏ j, p (v j)) ∧
    (∑ v : Fin n → Ω, ∏ j, (1-η)*b (v j)) = (1-η)^n := by
  constructor
  · intro v; exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg (sub_nonneg.mpr hη) (hb _)) (fun j _ => h _)
  · classical
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => (1-η)*b i)]
    simp [← Finset.mul_sum, h1]

theorem quartet_witness (sw : Bool) (b η : ℝ) (hb : 0 < b) (hb' : b < 1)
    (hη : 0 < η) (hη' : η < 1) :
    (∑ v, quartetLaw sw b η v) = 1 ∧ (∀ v, 0 < quartetLaw sw b η v) ∧
    ∀ i j : Fin 4, i ≠ j → (joint (coord i) (coord j) (quartetLaw sw b η)).det =
      ((1-η)*b + (if sameSide sw i j then η else 0))/4 := by
  have basepos (v : Quartet) : 0 < baseline b v := by
    dsimp [baseline]; split <;> positivity
  constructor
  · cases sw <;> norm_num [quartetLaw, baseline, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  constructor
  · intro v; unfold quartetLaw
    apply add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hη') (basepos v))
    split <;> split <;> positivity
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals cases sw <;> norm_num [joint, coord, quartetLaw, baseline, sameSide,
      Matrix.det_fin_two, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem quartet_lower {T : Type} [DecidableEq T] (n : ℕ) (b η : ℝ)
    (hb : 0 < b) (hb' : b < 1) (hη : 0 < η) (hη' : η < 1)
    (a d : T) (hne : a ≠ d) (est : (Fin n → Quartet) → T) :
    (1-η)^n/2 ≤ max
      (∑ v, if est v = a then 0 else ∏ j, quartetLaw false b η (v j))
      (∑ v, if est v = d then 0 else ∏ j, quartetLaw true b η (v j)) := by
  classical
  have basepos (v : Quartet) : 0 ≤ baseline b v := by dsimp [baseline]; split <;> positivity
  have base1 : ∑ v, baseline b v = 1 := by
    norm_num [baseline, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have domination sw (v : Quartet) : (1-η)*baseline b v ≤ quartetLaw sw b η v := by
    dsimp [quartetLaw]; split <;> split <;> nlinarith
  have left := common_iid n (quartetLaw false b η) (baseline b) η hη'.le basepos base1 (domination false)
  have right := common_iid n (quartetLaw true b η) (baseline b) η hη'.le basepos base1 (domination true)
  rw [← left.2]
  apply common_component a d hne est _ _ _ _ left.1 right.1
  intro i; apply Finset.prod_nonneg; intro j _; exact mul_nonneg (by positivity) (basepos _)

end LogDetRate
