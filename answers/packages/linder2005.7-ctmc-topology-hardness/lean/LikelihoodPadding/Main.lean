module
public import LikelihoodPadding.Defs

@[expose] public section

namespace LikelihoodPadding

open scoped BigOperators
open Finset

variable {r n v s : ℕ}

/-- Lemma 2, scalar consequences of the competitive padding likelihood. -/
theorem padding_product_and_mass (hr : 0 < r) (π a : State r → ℝ)
    (πdist : ProbabilityVector π) (πpos : ∀ i, 0 < π i) (apos : ∀ i, 0 < a i)
    (_aMass : (∑ i, a i) ≤ 1) (b : ℝ) (bpos : 0 ≤ b)
    (stable : (∀ i, π i = 1 / (r : ℝ)) ∨ (∀ i, a i ≤ π i))
    (competitive : Real.log (∏ i, π i) - Real.log (∏ i, a i) ≤ b) :
    (∏ i, π i) * Real.exp (-b) ≤ (∏ i, a i) ∧ 1 - b ≤ ∑ i, a i := by
  classical
  have hp : 0 < ∏ i, π i := prod_pos (fun i _ => πpos i)
  have ha : 0 < ∏ i, a i := prod_pos (fun i _ => apos i)
  have hex := Real.exp_le_exp.mpr (show Real.log (∏ i, π i) - b ≤ Real.log (∏ i, a i) by linarith)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp, Real.exp_log ha] at hex
  refine ⟨hex, ?_⟩
  let loss (i : State r) := Real.log (π i) - Real.log (a i)
  have hsum : ∑ i, loss i ≤ b := by
    simpa only [loss, sum_sub_distrib, ← Real.log_prod (fun i _ => (πpos i).ne'),
      ← Real.log_prod (fun i _ => (apos i).ne')] using competitive
  have hpoint (i : State r) : 1 - a i / π i ≤ loss i := by
    have h := Real.log_le_sub_one_of_pos (div_pos (apos i) (πpos i))
    rw [Real.log_div (apos i).ne' (πpos i).ne'] at h
    dsimp [loss]
    linarith
  have hscaled (i : State r) : π i - a i ≤ π i * loss i := by
    have h := mul_le_mul_of_nonneg_left (hpoint i) (πpos i).le
    have he : π i * (1 - a i / π i) = π i - a i := by field_simp [(πpos i).ne']
    rwa [he] at h
  have hsumScaled : 1 - (∑ i, a i) ≤ ∑ i, π i * loss i := by
    have h := sum_le_sum (fun i (_ : i ∈ univ) => hscaled i)
    simpa only [sum_sub_distrib, πdist.2] using h
  rcases stable with hu | hs
  · have h1 : 0 < (r : ℝ) := by exact_mod_cast hr
    have h2 : (1 : ℝ) / r ≤ 1 := (div_le_one h1).2 (by exact_mod_cast hr)
    have hle : ∑ i, π i * loss i ≤ b := by
      simp only [hu, ← mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
        (mul_le_of_le_one_left bpos h2)
    linarith
  · have hn (i : State r) : 0 ≤ loss i :=
      sub_nonneg.mpr (Real.log_le_log (apos i) (hs i))
    have hle : ∑ i, π i * loss i ≤ b := by
      calc
        _ ≤ ∑ i, π i * b := sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left
            ((single_le_sum (fun j (_ : j ∈ univ) => hn j) (mem_univ i)).trans hsum)
            (πpos i).le)
        _ = _ := by rw [← sum_mul, πdist.2, one_mul]
    linarith

private theorem sum_le_injective_image {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (g : B → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x, g (f x)) ≤ ∑ x, g x := by
  classical
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)

private theorem abs_det_le_perm (A : MatrixR r) :
    |A.det| ≤ ∑ σ : Equiv.Perm (State r), ∏ i, |A i (σ i)| := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl
  intro σ _
  have h : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    exact_mod_cast Equiv.Perm.sign_abs σ
  simp [abs_mul, h, abs_prod]

private theorem abs_det_le_row_sums (A : MatrixR r) :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  rw [Fintype.prod_sum]
  exact (abs_det_le_perm A).trans (sum_le_injective_image
    (fun σ : Equiv.Perm (State r) => ⇑σ) (fun _ _ h => Equiv.ext (congrFun h))
    (fun f => ∏ i, |A i (f i)|) (fun f => prod_nonneg (fun i _ => abs_nonneg _)))

/-- Lemma 2, determinant lower bound through a nonnegative perturbation. -/
theorem pair_determinant_lower (a : State r → ℝ) (remainder : MatrixR r)
    (J : MatrixR r) (D b : ℝ) (Dpos : 0 < D) (_bpos : 0 ≤ b)
    (apos : ∀ i, 0 ≤ a i) (rpos : ∀ i j, 0 ≤ remainder i j)
    (decompose : J = Matrix.diagonal a + remainder)
    (rows : ∀ i, ∑ j, J i j ≤ 1)
    (small : (∑ i, ∑ j, remainder i j) ≤ b)
    (product : D * Real.exp (-b) ≤ ∏ i, a i) :
    D * (1 - (1 + D⁻¹) * b) ≤ J.det := by
  classical
  let A (U : Finset (State r)) : MatrixR r := fun i j =>
    if i ∈ U then J i j else Matrix.diagonal a i j
  have hd (i j : State r) : 0 ≤ Matrix.diagonal a i j := by
    by_cases h : i = j <;> simp [Matrix.diagonal, h, apos]
  have hJ (i j : State r) : 0 ≤ J i j := by
    rw [decompose]
    exact add_nonneg (hd i j) (rpos i j)
  have hdrow (i : State r) : ∑ j, Matrix.diagonal a i j ≤ 1 := by
    refine (sum_le_sum (fun j (_ : j ∈ univ) => ?_)).trans (rows i)
    rw [decompose]
    exact le_add_of_nonneg_right (rpos i j)
  have hA (U : Finset (State r)) (i : State r) : ∑ j, |A U i j| ≤ 1 := by
    by_cases hi : i ∈ U
    · simpa [A, hi, abs_of_nonneg (hJ i _)] using rows i
    · simpa [A, hi, abs_of_nonneg (hd i _)] using hdrow i
  have updateBound (U : Finset (State r)) (i : State r) :
      |((A U).updateRow i (remainder i)).det| ≤ ∑ j, remainder i j := by
    refine (abs_det_le_row_sums _).trans ?_
    rw [← prod_erase_mul _ _ (mem_univ i), Matrix.updateRow_self]
    have hprod : (∏ k ∈ univ.erase i, ∑ j, |(A U).updateRow i (remainder i) k j|) ≤ 1 := by
      calc
        _ ≤ ∏ _k ∈ (univ : Finset (State r)).erase i, (1 : ℝ) := by
          apply prod_le_prod₀ (fun k _ => sum_nonneg (fun j _ => abs_nonneg _))
          intro k hk
          rw [Matrix.updateRow_ne (ne_of_mem_erase hk)]
          exact hA U k
        _ = 1 := by simp
    have hn : 0 ≤ ∑ j, remainder i j := sum_nonneg (fun j _ => rpos i j)
    simpa only [abs_of_nonneg (rpos i _)] using (mul_le_of_le_one_left hn hprod)
  have hdiff (U : Finset (State r)) :
      |(A U).det - (Matrix.diagonal a).det| ≤ ∑ i ∈ U, ∑ j, remainder i j := by
    induction U using Finset.induction_on with
    | empty =>
      have he : A ∅ = Matrix.diagonal a := by ext i j; simp [A]
      simp [he]
    | insert i U hi ih =>
      have hU : (A U).updateRow i (Matrix.diagonal a i) = A U := by
        ext k j
        by_cases hk : k = i
        · subst k
          rw [Matrix.updateRow_self]
          simp [A, hi]
        · rw [Matrix.updateRow_ne hk]
      have hnew : A (insert i U) =
          (A U).updateRow i (Matrix.diagonal a i + remainder i) := by
        ext k j
        by_cases hk : k = i
        · subst k
          rw [Matrix.updateRow_self]
          simp [A, decompose]
        · rw [Matrix.updateRow_ne hk]
          simp [A, hk]
      rw [hnew, Matrix.det_updateRow_add, hU, sum_insert hi]
      calc
        _ = |((A U).det - (Matrix.diagonal a).det) + ((A U).updateRow i (remainder i)).det| := by
          congr 1
          ring
        _ ≤ |(A U).det - (Matrix.diagonal a).det| + |((A U).updateRow i (remainder i)).det| :=
          abs_add_le _ _
        _ ≤ _ := by simpa only [add_comm] using add_le_add ih (updateBound U i)
  have hu : A univ = J := by ext i j; simp [A]
  have hbound := hdiff univ
  rw [hu, Matrix.det_diagonal] at hbound
  have hprod : D * (1 - b) ≤ ∏ i, a i := by
    have h := Real.add_one_le_exp (-b)
    rw [neg_add_eq_sub] at h
    exact (mul_le_mul_of_nonneg_left h Dpos.le).trans product
  have hDn : D * D⁻¹ = 1 := mul_inv_cancel₀ Dpos.ne'
  have htarget : D * (1 - (1 + D⁻¹) * b) = D * (1 - b) - b := by
    linear_combination -b * hDn
  rw [htarget]
  linarith [(neg_abs_le (J.det - ∏ i, a i))]

private theorem restrict_perm_inj (i : State r) :
    Function.Injective (fun σ : Equiv.Perm (State r) => fun j : {j : State r // j ≠ i} => σ j) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  by_cases hj : j = i
  · subst j
    let k := τ.symm (σ i)
    by_cases hk : k = i
    · have he : τ k = σ i := τ.apply_symm_apply _
      rw [hk] at he
      exact he.symm
    · have hsame := congrFun h ⟨k, hk⟩
      have hσk : σ k = σ i := hsame.trans (τ.apply_symm_apply _)
      exact (hk (σ.injective hσk)).elim
  · exact congrFun h ⟨j, hj⟩

private theorem det_le_row_max (P : MatrixR r) (hs : Stochastic P)
    (i k : State r) (hmax : ∀ j, P i j ≤ P i k) : |P.det| ≤ P i k := by
  refine (abs_det_le_perm P).trans ?_
  calc
    _ ≤ ∑ σ : Equiv.Perm (State r), P i k * ∏ j : {j : State r // j ≠ i}, P j (σ j) := by
      apply sum_le_sum
      intro σ _
      simp only [abs_of_nonneg (hs.1 _ _)]
      rw [← prod_erase_mul _ _ (mem_univ i)]
      have he : (∏ j ∈ (univ : Finset (State r)).erase i, P j (σ j)) =
          ∏ j : {j : State r // j ≠ i}, P j (σ j) :=
        prod_subtype _ (p := fun j => j ≠ i) (fun j => by simp) _
      rw [he]
      simpa only [mul_comm (P i k)] using
        mul_le_mul_of_nonneg_left (hmax (σ i)) (prod_nonneg (fun j _ => hs.1 _ _))
    _ = P i k * ∑ σ : Equiv.Perm (State r), ∏ j : {j : State r // j ≠ i}, P j (σ j) := by
      rw [mul_sum]
    _ ≤ P i k * ∑ f : {j : State r // j ≠ i} → State r, ∏ j : {j : State r // j ≠ i}, P j (f j) :=
      mul_le_mul_of_nonneg_left (sum_le_injective_image _ (restrict_perm_inj i)
        (fun f => ∏ j : {j : State r // j ≠ i}, P j (f j))
        (fun f => prod_nonneg (fun j _ => hs.1 _ _))) (hs.1 i k)
    _ = _ := by rw [← Fintype.prod_sum]; simp [hs.2]

private theorem row_delta_norm (P : MatrixR r) (hs : Stochastic P) (i j : State r) :
    (∑ k, |P i k - if k = j then 1 else 0|) = 2 * (1 - P i j) := by
  have hle : P i j ≤ 1 := by
    simpa only [hs.2 i] using single_le_sum (fun k (_ : k ∈ univ) => hs.1 i k) (mem_univ j)
  have he : ∑ k ∈ univ.erase j, |P i k - if k = j then 1 else 0| =
      ∑ k ∈ univ.erase j, P i k := by
    apply sum_congr rfl
    intro k hk
    simp [ne_of_mem_erase hk, abs_of_nonneg (hs.1 i k)]
  rw [← sum_erase_add _ _ (mem_univ j), he]
  simp only [ite_true, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hsum := sum_erase_add univ (P i) (mem_univ j)
  rw [hs.2 i] at hsum
  linarith

/-- Determinant factorization for a pair table given its shared ancestor. -/
theorem pair_joint_determinant (A B : MatrixR r) (μ : State r → ℝ) :
    (A.transpose * Matrix.diagonal μ * B).det = A.det * (∏ i, μ i) * B.det := by
  simp [Matrix.det_mul]

/-- Lemma 3, each almost-maximal stochastic determinant supplies a permutation. -/
theorem near_permutation (P : MatrixR r) (stochastic : Stochastic P)
    (η : ℝ) (hη : 0 ≤ η) (small : η < 1/5)
    (large : 1 - η ≤ |P.det|) :
    ∃ σ : Equiv.Perm (State r), ∀ i, 1 - 2*η ≤ P i (σ i) := by
  classical
  have hchoice (i : State r) : ∃ k : State r, ∀ j, P i j ≤ P i k := by
    obtain ⟨k, _, hk⟩ := exists_max_image univ (P i) ⟨i, mem_univ _⟩
    exact ⟨k, fun j => hk j (mem_univ _)⟩
  choose σ hσ using hchoice
  have hstrong (i : State r) : 1 - η ≤ P i (σ i) :=
    large.trans (det_le_row_max P stochastic i (σ i) (hσ i))
  have hhigh (i : State r) : 1 - 2*η ≤ P i (σ i) :=
    (show 1 - 2*η ≤ 1 - η by linarith).trans (hstrong i)
  have hInj : Function.Injective σ := by
    intro i k hsame
    by_contra hne
    let A := P.updateRow i (P i - P k)
    let Z := P.updateRow i (P k)
    have hZ : Z.det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      change P.updateRow i (P k) i = P.updateRow i (P k) k
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hne)]
    have hdet : A.det = P.det := by
      have h := Matrix.det_updateRow_add P i (P i - P k) (P k)
      simpa [A, Z, hZ, sub_add_cancel] using h.symm
    have hdist : ∑ j, |P i j - P k j| ≤ 4*η := by
      let u (j : State r) : ℝ := if j = σ i then 1 else 0
      have ht : ∑ j, |P i j - P k j| ≤ ∑ j, (|P i j - u j| + |P k j - u j|) := by
        apply sum_le_sum
        intro j _
        simpa only [abs_sub_comm (u j) (P k j)] using abs_sub_le (P i j) (u j) (P k j)
      rw [sum_add_distrib] at ht
      have hi := row_delta_norm P stochastic i (σ i)
      have hk := row_delta_norm P stochastic k (σ k)
      rw [← hsame] at hk
      change (∑ j, |P i j - u j|) = _ at hi
      change (∑ j, |P k j - u j|) = _ at hk
      rw [hi, hk] at ht
      have hk' := hstrong k
      rw [← hsame] at hk'
      linarith [hstrong i]
    have hbound := abs_det_le_row_sums A
    have hprod : (∏ j ∈ univ.erase i, ∑ k, |A j k|) = 1 := by
      apply prod_eq_one
      intro j hj
      rw [show A j = P j from Matrix.updateRow_ne (ne_of_mem_erase hj)]
      simp [abs_of_nonneg (stochastic.1 j _), stochastic.2]
    rw [← prod_erase_mul _ _ (mem_univ i), hprod, one_mul, hdet] at hbound
    have h := large.trans (hbound.trans (show (∑ j, |A i j|) ≤ 4*η by
      simpa only [A, Matrix.updateRow_self, Pi.sub_apply] using hdist))
    linarith
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hInj), hhigh⟩

/-- Lemma 3, agreement of preferred leaf labels and removal of edge permutations.
    `separation` supplies the probability of following the preferred path in the tree. -/
theorem leaf_gauge_agreement (M : MarkovMechanism r n v s)
    (preferred : Fin s → Equiv.Perm (State r)) (pathLabels : Fin v → Equiv.Perm (State r))
    (anchor : Fin n) (η b D : ℝ) (_ηpos : 0 ≤ η) (Dpos : 0 < D)
    (ηsmall : η < 1 / 5) (pathBound : 4 * (s : ℝ) * η ≤ 1 / 2) (bsmall : b < D / 4)
    (rootMass : ∀ i, D * (1 - η) ≤ M.rootMass i)
    (chosen : ∀ e i, 1 - 2*η ≤ M.matrix e i (preferred e i))
    (composition : ∀ e, pathLabels (M.dst e) = (pathLabels (M.src e)).trans (preferred e))
    (offdiag : Fin n → Fin n → ℝ) (pairMass : ∀ x y, offdiag x y ≤ b)
    (separation : ∀ x y i, pathLabels (M.leaf x) i ≠ pathLabels (M.leaf y) i →
      M.rootMass i * (1 - 4 * (s : ℝ) * η) ≤ offdiag x y) :
    let g := fun w => labelGauge (pathLabels w) (pathLabels (M.leaf anchor))
    (∀ x, g (M.leaf x) = Equiv.refl _) ∧
    (∀ e i j, i ≠ j → relabelMatrix (M.matrix e) (g (M.src e)) (g (M.dst e)) i j ≤ 2 * η) := by
  dsimp only
  have he (x : Fin n) : pathLabels (M.leaf x) = pathLabels (M.leaf anchor) := by
    apply Equiv.ext
    intro i
    by_contra hc
    have hμ : D / 2 < M.rootMass i := by
      have hh := mul_pos Dpos (show 0 < 1 / 2 - η by linarith)
      nlinarith [rootMass i]
    have he := separation x anchor i hc
    have hb := pairMass x anchor
    have ht : M.rootMass i * (1 / 2) ≤ M.rootMass i * (1 - 4 * (s : ℝ) * η) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine ⟨fun x => ?_, fun e i j hij => ?_⟩
  · rw [he x]
    simp [labelGauge]
  · let g (w : Fin v) := labelGauge (pathLabels w) (pathLabels (M.leaf anchor))
    let x := (g (M.src e)).symm i
    let y := (g (M.dst e)).symm j
    have hg (u : State r) : g (M.dst e) (preferred e u) = g (M.src e) u := by
      dsimp [g, labelGauge]
      rw [composition e]
      simp
    have hne : preferred e x ≠ y := by
      intro hh
      have heq := hg x
      rw [hh] at heq
      exact hij (by simpa [x, y] using heq.symm)
    have hrow : M.matrix e x (preferred e x) + M.matrix e x y ≤ 1 := by
      have ht := sum_le_sum_of_subset_of_nonneg (subset_univ ({preferred e x, y} : Finset (State r)))
        (fun z _ _ => (M.edgeStochastic e).1 x z)
      simpa only [sum_pair hne, (M.edgeStochastic e).2 x] using ht
    change M.matrix e x y ≤ 2 * η
    linarith [chosen e x]

/-- Relabeling each hidden vertex preserves the observed weight exactly. -/
theorem hidden_relabeling_preserves_weight (M : MarkovMechanism r n v s)
    (g : Fin v → Equiv.Perm (State r)) (fixed : ∀ i, g (M.leaf i) = Equiv.refl _)
    (pattern : Fin n → State r) :
    (∑ a : Fin v → State r, if ∀ i, a (M.leaf i) = pattern i then
      M.rootMass ((g M.root).symm (a M.root)) *
        ∏ e, relabelMatrix (M.matrix e) (g (M.src e)) (g (M.dst e)) (a (M.src e)) (a (M.dst e))
      else 0) = siteProbability M pattern := by
  classical
  unfold siteProbability
  let changeLabels := Equiv.piCongrRight g
  apply Fintype.sum_equiv changeLabels.symm
  intro a
  have hobs (i : Fin n) : changeLabels.symm a (M.leaf i) = a (M.leaf i) := by
    change (g (M.leaf i)).symm (a (M.leaf i)) = _
    rw [fixed i]
    rfl
  simp only [hobs]
  rfl

/-- Section 3, the finite assignment-count bound and the geometric envelope. -/
theorem extension_probability_bound (changes : ℕ) (δ p : ℝ)
    (hδ : 0 ≤ δ) (small : (s : ℝ) * ((r - 1 : ℕ) : ℝ) * δ ≤ 1/2)
    (probabilityBound : p ≤
      ∑ j ∈ Finset.Icc changes s,
        (r : ℝ) * (Nat.choose s j : ℝ) * (((r - 1 : ℕ) : ℝ) * δ) ^ j) :
    p ≤ 2 * (r : ℝ) * ((s : ℝ) * ((r - 1 : ℕ) : ℝ) * δ) ^ changes := by
  let x : ℝ := ((r - 1 : ℕ) : ℝ) * δ
  let q : ℝ := (s : ℝ) * x
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hq : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) hx
  have hq' : q ≤ 1/2 := by simpa [q, x, mul_assoc] using small
  have geom (n : ℕ) : ∑ j ∈ range n, q ^ j ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', pow_zero]
      simp only [pow_succ', ← mul_sum]
      have h := mul_le_mul_of_nonneg_left ih hq
      nlinarith
  calc
    p ≤ ∑ j ∈ Icc changes s, (r : ℝ) * (Nat.choose s j : ℝ) * x ^ j := probabilityBound
    _ ≤ ∑ j ∈ Icc changes s, (r : ℝ) * q ^ j := by
      apply sum_le_sum
      intro j _
      have hc : (Nat.choose s j : ℝ) ≤ (s : ℝ)^j := by
        exact_mod_cast Nat.choose_le_pow s j
      simp only [q, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (pow_nonneg hx _))
        (Nat.cast_nonneg _)
    _ = (r : ℝ) * q ^ changes * ∑ j ∈ range (s + 1 - changes), q ^ j := by
      have hi : Icc changes s = Ico changes (s + 1) := by
        ext j
        simp [mem_Icc, mem_Ico]
      rw [hi, sum_Ico_eq_sum_range, mul_sum]
      simp [pow_add, mul_assoc]
    _ ≤ 2 * (r : ℝ) * q ^ changes := by
      rw [show 2 * (r : ℝ) * q ^ changes = (r : ℝ) * q ^ changes * 2 by ring]
      exact mul_le_mul_of_nonneg_left (geom _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
    _ = _ := by simp [q, x, mul_assoc]

/-- Equation (4), lifting the pointwise estimates and witness to the optimized score. -/
theorem two_sided_score_transfer {Parameter : Type} (allowed : Set Parameter) (loss : Parameter → ℝ)
    (scale changes ε lowerPenalty upperPenalty : ℝ)
    (lowerBudget : lowerPenalty ≤ ε * changes * scale)
    (upperBudget : upperPenalty ≤ ε * changes * scale)
    (lower : ∀ θ ∈ allowed, changes * scale - lowerPenalty ≤ loss θ)
    (upperWitness : ∃ θ ∈ allowed, loss θ ≤ changes * scale + upperPenalty) :
    (1 - ε) * changes * scale ≤ sInf (loss '' allowed) ∧
      sInf (loss '' allowed) ≤ (1 + ε) * changes * scale := by
  obtain ⟨θ, hθ, hw⟩ := upperWitness
  have hb : BddBelow (loss '' allowed) := ⟨changes * scale - lowerPenalty, by
    rintro x ⟨ψ, hψ, rfl⟩
    exact lower ψ hψ⟩
  constructor
  · refine le_csInf (⟨loss θ, Set.mem_image_of_mem loss hθ⟩ : (loss '' allowed).Nonempty) ?_
    rintro x ⟨ψ, hψ, rfl⟩
    nlinarith [lower ψ hψ]
  · have hu := csInf_le hb (Set.mem_image_of_mem loss hθ)
    nlinarith

/-- Theorem 1, the score separation for the rational threshold of Equation (1).
    Log-score comparisons concern positive model likelihoods. -/
theorem rational_gap_separation {Parameter : Type} (lossProbability : Parameter → ℝ)
    (N k S a : ℕ) (D minRoot p d : ℚ) (ε gap : ℝ)
    (thresholdPositive : 0 < threshold r N k S a D minRoot p d)
    (scaledGap : (1 + ε) * (a : ℝ) * Real.log (N : ℝ) <
      (1 - ε) * (1 + gap) * (a : ℝ) * Real.log (N : ℝ))
    (thresholdCost : -Real.log (threshold r N k S a D minRoot p d : ℝ) +
      (N : ℝ) * Real.log (D : ℝ) ≤ (1 + ε) * (a : ℝ) * Real.log (N : ℝ))
    (noLower : ∀ θ, 0 < lossProbability θ →
      (1 - ε) * (1 + gap) * (a : ℝ) * Real.log (N : ℝ) ≤
        -Real.log (lossProbability θ) + (N : ℝ) * Real.log (D : ℝ)) :
    ∀ θ, lossProbability θ < (threshold r N k S a D minRoot p d : ℝ) := by
  intro θ
  have ht : 0 < (threshold r N k S a D minRoot p d : ℝ) := by exact_mod_cast thresholdPositive
  by_contra! hn
  have hp := ht.trans_le hn
  have hlog := Real.log_le_log ht hn
  linarith [noLower θ hp]

end LikelihoodPadding
