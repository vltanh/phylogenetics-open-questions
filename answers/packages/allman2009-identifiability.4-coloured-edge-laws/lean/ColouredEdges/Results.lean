import ColouredEdges.Model

open scoped BigOperators Matrix

namespace ColouredEdges

noncomputable section

theorem product_sum_matching {ι C D : Type*} [Fintype ι] [Fintype C]
    [DecidableEq ι] [DecidableEq D]
    (collapse : C → D) (y : ι → D) (f : ι → C → ℝ) :
    (∏ i, ∑ c ∈ Finset.univ.filter (fun c => collapse c = y i), f i c) =
      ∑ x ∈ Finset.univ.filter (fun x : ι → C => collapse ∘ x = y), ∏ i, f i (x i) := by
  simp only [Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : collapse ∘ x = y
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    exact ite_eq_left (congrFun h i)
  · rw [ite_eq_right h]
    have h' : ∃ i, collapse (x i) ≠ y i := by
      by_contra! hpoint
      exact h (funext hpoint)
    obtain ⟨i, hi⟩ := h'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem coarsened_conditional_is_marginal (M : BlockModel r s) (n : ℕ)
    (collapse : Fin s → Bool) (a : Fin n → Fin r) (Y : Edge n → Bool) :
    conditionalCoarsened M collapse a Y =
      ∑ X ∈ Finset.univ.filter (fun X : Edge n → Fin s => collapse ∘ X = Y),
        conditionalColours M a X := by
  exact product_sum_matching collapse Y
    (fun e c => M.edge (a e.val.1) (a e.val.2) c)

theorem coarsening_preserves_row_rank (M : BlockModel r s) (n : ℕ)
    (collapse : Fin s → Bool)
    (h : Function.Injective (fun z : (Fin n → Fin r) → ℝ => fun Y : Edge n → Bool =>
      ∑ a : Fin n → Fin r, z a * conditionalCoarsened M collapse a Y)) :
    Function.Injective (fun z : (Fin n → Fin r) → ℝ => fun X : Edge n → Fin s =>
      ∑ a : Fin n → Fin r, z a * conditionalColours M a X) := by
  classical
  intro z w hz
  apply h
  ext Y
  simp only [coarsened_conditional_is_marginal, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro X _
  exact congrFun hz X

def evalMatrix (M : BlockModel r s) (d : ℕ) : Matrix (Word d s) (Fin r) ℝ :=
  fun u a => evaluation M u a

theorem evalMatrix_injective (M : BlockModel r s) (d : ℕ) (h : fullStarRank M d) :
    Function.Injective (evalMatrix M d).mulVec := by
  exact h

theorem prior_diagonal_isUnit (M : BlockModel r s) (h : ∀ a, 0 < M.prior a) :
    IsUnit (Matrix.diagonal M.prior) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => (h a).ne'

theorem gram_eq_matrix (M : BlockModel r s) (d : ℕ) :
    (fun u v : Word d s => gram M u v) =
      evalMatrix M d * Matrix.diagonal M.prior * (evalMatrix M d)ᵀ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evalMatrix, gram]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem addedSpoke_eq_matrix (M : BlockModel r s) (d : ℕ) (c : Fin s) :
    (fun u v : Word d s => addedSpoke M c u v) =
      evalMatrix M d * Matrix.diagonal (fun a => M.prior a * signature M a c) *
        (evalMatrix M d)ᵀ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, evalMatrix, addedSpoke]
  apply Finset.sum_congr rfl
  intro a _
  ring

private def edgeMatrix (M : BlockModel r s) (c : Fin s) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b => M.edge a b c

theorem joinedStar_eq_matrix (M : BlockModel r s) (d : ℕ) (c : Fin s) :
    (fun u v : Word d s => joinedStar M c u v) =
      evalMatrix M d * Matrix.diagonal M.prior *
        edgeMatrix M c * Matrix.diagonal M.prior * (evalMatrix M d)ᵀ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [Matrix.mul_apply, evalMatrix, joinedStar, edgeMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.diagonal_apply, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem eval_left_inverse (M : BlockModel r s) (d : ℕ) (h : fullStarRank M d) :
    ∃ L : Matrix (Fin r) (Word d s) ℝ, L * evalMatrix M d = 1 := by
  classical
  obtain ⟨g, hg⟩ := (evalMatrix M d).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (evalMatrix_injective M d h))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply (LinearMap.toMatrix' (R := ℝ)).symm.injective
  change Matrix.toLin' (LinearMap.toMatrix' g * _) = Matrix.toLin' 1
  rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
  change g.comp _ = LinearMap.id
  simpa [Matrix.toLin'_apply'] using hg

private theorem sandwich {U I J : Type*} [Fintype U] [Fintype I] [Fintype J]
    (L : Matrix I U ℝ) (A : Matrix U J ℝ) (D : Matrix J J ℝ) :
    L * (A * D * Aᵀ) * Lᵀ = (L * A) * D * (L * A)ᵀ := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem star_gram_rules_out_fewer_groups (M : BlockModel r s) (N : BlockModel r' s)
    (d : ℕ) (hprior : ∀ a, 0 < M.prior a) (hrank : fullStarRank M d)
    (hgram : ∀ u v : Word d s, gram M u v = gram N u v) : r ≤ r' := by
  classical
  obtain ⟨L, hL⟩ := eval_left_inverse M d hrank
  have heq : evalMatrix M d * Matrix.diagonal M.prior * (evalMatrix M d)ᵀ =
      evalMatrix N d * Matrix.diagonal N.prior * (evalMatrix N d)ᵀ := by
    rw [← gram_eq_matrix, ← gram_eq_matrix]
    exact funext fun u => funext (hgram u)
  have hD : Matrix.diagonal M.prior =
      (L * evalMatrix N d) * Matrix.diagonal N.prior * (L * evalMatrix N d)ᵀ := by
    have h := congrArg (fun G : Matrix (Word d s) (Word d s) ℝ => L * G * Lᵀ) heq
    rw [sandwich, sandwich, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h
  have hd : (Matrix.diagonal M.prior).rank = r := by
    simpa using Matrix.rank_of_isUnit _ (prior_diagonal_isUnit M hprior)
  rw [hD] at hd
  rw [← hd]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height _)

private theorem signature_injective_of_eval (M : BlockModel r s) (d : ℕ)
    (h : LinearIndependent ℝ (evalMatrix M d).col) :
    Function.Injective (signature M) := by
  intro i j hij
  apply h.injective
  funext u
  change evaluation M u i = evaluation M u j
  unfold evaluation
  rw [hij]

theorem star_signatures_identify (M N : BlockModel r s) (d : ℕ)
    (hprior : ∀ a, 0 < M.prior a) (hrank : fullStarRank M d)
    (hgram : ∀ u v : Word d s, gram M u v = gram N u v)
    (hspoke : ∀ c (u v : Word d s), addedSpoke M c u v = addedSpoke N c u v) :
    ∃ p : Fin r ≃ Fin r, ∀ a, signature N a = signature M (p a) := by
  classical
  obtain ⟨L, hL⟩ := eval_left_inverse M d hrank
  let T := L * evalMatrix N d
  let W := Matrix.diagonal N.prior * Tᵀ
  have gramEq : Matrix.diagonal M.prior = T * W := by
    have h : (fun u v : Word d s => gram M u v) =
        (fun u v : Word d s => gram N u v) := funext fun u => funext (hgram u)
    rw [gram_eq_matrix, gram_eq_matrix] at h
    have hg := congrArg (fun G : Matrix (Word d s) (Word d s) ℝ => L * G * Lᵀ) h
    rw [sandwich, sandwich, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc] at hg
    exact hg
  have hTW : IsUnit (T * W) := gramEq ▸ prior_diagonal_isUnit M hprior
  have hT : IsUnit T := isUnit_of_mul_isUnit_left hTW
  have hW : IsUnit W := isUnit_of_mul_isUnit_right hTW
  have hσ : ∀ c : Fin s, Matrix.diagonal (fun a => signature M a c) * T =
      T * Matrix.diagonal (fun a => signature N a c) := by
    intro c
    apply hW.isRegular.right
    have h : (fun u v : Word d s => addedSpoke M c u v) =
        (fun u v : Word d s => addedSpoke N c u v) := funext fun u => funext (hspoke c u)
    rw [addedSpoke_eq_matrix, addedSpoke_eq_matrix] at h
    have hg := congrArg (fun G : Matrix (Word d s) (Word d s) ℝ => L * G * Lᵀ) h
    rw [sandwich, sandwich, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hg
    have hdM : Matrix.diagonal (fun a => signature M a c) * Matrix.diagonal M.prior =
        Matrix.diagonal (fun a => M.prior a * signature M a c) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    have hdN : Matrix.diagonal (fun a => signature N a c) * Matrix.diagonal N.prior =
        Matrix.diagonal (fun a => N.prior a * signature N a c) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    rw [← hdM, ← hdN, gramEq] at hg
    simpa only [T, W, Matrix.mul_assoc] using hg
  have matchSignature : ∀ i j, T i j ≠ 0 → signature N j = signature M i := by
    intro i j hij
    funext c
    have h := congrArg (fun X : Matrix (Fin r) (Fin r) ℝ => X i j) (hσ c)
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    exact mul_left_cancel₀ hij (h.symm.trans (mul_comm _ _))
  have hcolumn : ∀ j, ∃ i, T i j ≠ 0 := by
    intro j
    by_contra! hz
    exact (Matrix.linearIndependent_cols_of_isUnit hT).ne_zero j (funext hz)
  choose p hp using hcolumn
  have hN : (evalMatrix N d).mulVec.Injective := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_isUnit hT
    simp only [T, ← Matrix.mulVec_mulVec, hxy]
  have hNsig := signature_injective_of_eval N d (Matrix.mulVec_injective_iff.mp hN)
  have hinj : Function.Injective p := by
    intro a b hab
    apply hNsig
    rw [matchSignature _ _ (hp a), matchSignature _ _ (hp b), hab]
  let e := Equiv.ofBijective p ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨e, fun j => matchSignature _ _ (hp j)⟩

private def relabel (N : BlockModel r s) (p : Fin r ≃ Fin r) : BlockModel r s :=
  ⟨fun a => N.prior (p a), fun a b c => N.edge (p a) (p b) c⟩

private theorem signature_relabel (N : BlockModel r s) (p : Fin r ≃ Fin r) (a : Fin r) :
    signature (relabel N p) a = signature N (p a) := by
  ext c
  unfold signature relabel
  exact p.sum_comp (fun b => N.edge (p a) b c * N.prior b)

private theorem evaluation_relabel (N : BlockModel r s) (p : Fin r ≃ Fin r)
    (d : ℕ) (u : Word d s) (a : Fin r) :
    evaluation (relabel N p) u a = evaluation N u (p a) := by
  simp [evaluation, signature_relabel]

private theorem star_relabel (N : BlockModel r s) (p : Fin r ≃ Fin r)
    (d : ℕ) (u : Word d s) :
    star (relabel N p) u = star N u := by
  simp only [star, evaluation_relabel]
  exact p.sum_comp (fun a => N.prior a * evaluation N u a)

private theorem joinedStar_relabel (N : BlockModel r s) (p : Fin r ≃ Fin r)
    (d : ℕ) (c : Fin s) (u v : Word d s) :
    joinedStar (relabel N p) c u v = joinedStar N c u v := by
  simp only [joinedStar, evaluation_relabel]
  change (∑ a, ∑ b, N.prior (p a) * N.prior (p b) * evaluation N u (p a) *
      evaluation N v (p b) * N.edge (p a) (p b) c) = _
  conv_lhs =>
    enter [2, a]
    rw [p.sum_comp (fun b => N.prior (p a) * N.prior b *
      evaluation N u (p a) * evaluation N v b * N.edge (p a) b c)]
  exact p.sum_comp (fun a => ∑ b, N.prior a * N.prior b * evaluation N u a *
    evaluation N v b * N.edge a b c)

private theorem star_eq_mulVec (M : BlockModel r s) (d : ℕ) :
    (fun u : Word d s => star M u) = (evalMatrix M d).mulVec M.prior := by
  funext u
  simp only [star, Matrix.mulVec, dotProduct, evalMatrix]
  congr 1
  funext a
  exact mul_comm _ _

private theorem identify_labeled (M N : BlockModel r s) (d : ℕ)
    (hprior : ∀ a, 0 < M.prior a) (hrank : fullStarRank M d)
    (hσ : signature M = signature N)
    (hs : ∀ u : Word d s, star M u = star N u)
    (hj : ∀ c (u v : Word d s), joinedStar M c u v = joinedStar N c u v) :
    M.prior = N.prior ∧ M.edge = N.edge := by
  classical
  have hE : evalMatrix M d = evalMatrix N d := by
    ext u a
    change evaluation M u a = evaluation N u a
    simp only [evaluation, hσ]
  have hp : M.prior = N.prior := by
    apply evalMatrix_injective M d hrank
    rw [← star_eq_mulVec, hE, ← star_eq_mulVec]
    exact funext hs
  refine ⟨hp, ?_⟩
  obtain ⟨L, hL⟩ := eval_left_inverse M d hrank
  let Q := Matrix.diagonal M.prior
  have hQ : IsUnit Q := prior_diagonal_isUnit M hprior
  funext a b c
  have h : (fun u v : Word d s => joinedStar M c u v) =
      (fun u v : Word d s => joinedStar N c u v) := funext fun u => funext (hj c u)
  rw [joinedStar_eq_matrix, joinedStar_eq_matrix, ← hE, ← hp] at h
  have h' := congrArg (fun G : Matrix (Word d s) (Word d s) ℝ => L * G * Lᵀ) h
  have comm (E : Matrix (Fin r) (Fin r) ℝ) :
      L * (evalMatrix M d * Q * E * Q * (evalMatrix M d)ᵀ) * Lᵀ =
      Q * E * Q := by
    rw [show evalMatrix M d * Q * E * Q * (evalMatrix M d)ᵀ =
      evalMatrix M d * (Q * E * Q) * (evalMatrix M d)ᵀ by simp only [Matrix.mul_assoc],
      sandwich, hL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  change L * (evalMatrix M d * Q * _ * Q * (evalMatrix M d)ᵀ) * Lᵀ =
    L * (evalMatrix M d * Q * _ * Q * (evalMatrix M d)ᵀ) * Lᵀ at h'
  rw [comm, comm] at h'
  exact congrArg (fun E : Matrix (Fin r) (Fin r) ℝ => E a b)
    (hQ.isRegular.left (hQ.isRegular.right h'))

theorem star_tables_identify (M N : BlockModel r s) (d : ℕ)
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hM : valid M) (_hN : valid N)
    (hrank : fullStarRank M d) (h : sameMarginals M N d) :
    sameParameters M N := by
  obtain ⟨p, hp⟩ := star_signatures_identify M N d hM.1 hrank h.2.1 h.2.2.1
  have hsigma : signature M = signature (relabel N p.symm) := by
    funext a
    rw [signature_relabel, hp, Equiv.apply_symm_apply]
  obtain ⟨hpr, he⟩ := identify_labeled M (relabel N p.symm) d hM.1 hrank hsigma
    (fun u => (h.1 u).trans (star_relabel N p.symm d u).symm)
    (fun c u v => (h.2.2.2 c u v).trans (joinedStar_relabel N p.symm d c u v).symm)
  refine ⟨p, ?_, ?_⟩
  · intro a
    simpa [relabel] using (congrFun hpr (p a)).symm
  · intro a b c
    simpa [relabel] using (congrFun (congrFun (congrFun he (p a)) (p b)) c).symm

theorem additive_profile_realization (prior : Fin r → ℝ) (profile : Fin r → Fin s → ℝ)
    (lo : ℝ) (hprior : ∀ a, 0 < prior a) (hmass : ∑ a, prior a = 1)
    (hprofile : ∀ a, ∑ c, profile a c = 1)
    (hclose : ∀ a c, lo < profile a c ∧ profile a c ≤ 2 * lo) :
    valid (additiveBlockModel prior profile) ∧
      (∀ a b c, 0 < (additiveBlockModel prior profile).edge a b c) ∧
      signature (additiveBlockModel prior profile) = profile := by
  have hpos : ∀ a b c, 0 < (additiveBlockModel prior profile).edge a b c := by
    intro a b c
    have hmean : (∑ j, prior j * profile j c) ≤ 2 * lo := calc
      _ ≤ ∑ j, prior j * (2 * lo) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hclose j c).2 (hprior j).le
      _ = 2 * lo := by rw [← Finset.sum_mul, hmass, one_mul]
    change 0 < profile a c + profile b c - ∑ j, prior j * profile j c
    linarith [(hclose a c).1, (hclose b c).1]
  refine ⟨⟨hprior, hmass, fun a b c => (hpos a b c).le, ?_, ?_⟩, hpos, ?_⟩
  · intro a b
    change ∑ c, (profile a c + profile b c - ∑ j, prior j * profile j c) = 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hprofile, hprofile, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hprofile, mul_one]
    rw [hmass]
    norm_num
  · intro a b c
    change profile a c + profile b c - _ = profile b c + profile a c - _
    rw [add_comm (profile a c) (profile b c)]
  · funext a c
    unfold signature
    change (∑ b, (profile a c + profile b c - (∑ j, prior j * profile j c)) * prior b) =
      profile a c
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum (a := ∑ j, prior j * profile j c), hmass]
    simp only [mul_one, mul_comm (profile _ c)]
    ring

private theorem signature_sum (M : BlockModel r s) (h : valid M) (i : Fin r) :
    ∑ c, signature M i c = 1 := by
  unfold signature
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h.2.2.2.1, one_mul]
  exact h.2.1

theorem distinct_signatures_full_rank (M : BlockModel r s)
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hM : valid M)
    (h : Function.Injective (signature M)) :
    fullStarRank M (r - 1) := by
  classical
  change (evalMatrix M (r - 1)).mulVec.Injective
  intro x y hxy
  funext a
  let other : Fin (r - 1) ≃ {b : Fin r // b ≠ a} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl]
      simp)).symm
  have hsep : ∀ j : Fin (r - 1),
      ∃ c, signature M a c ≠ signature M (other j) c := by
    intro j
    by_contra! heq
    exact (other j).property (h (funext heq)).symm
  choose color hc using hsep
  let coeff j c := ((if c = color j then 1 else 0) - signature M (other j) (color j)) /
    (signature M a (color j) - signature M (other j) (color j))
  have hlinear (j : Fin (r - 1)) (b : Fin r) :
      (∑ c : Fin s, coeff j c * signature M b c) =
        (signature M b (color j) - signature M (other j) (color j)) /
          (signature M a (color j) - signature M (other j) (color j)) := by
    simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, signature_sum M hM b, mul_one]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let row : Word (r - 1) s → ℝ := fun u => ∏ j, coeff j (u j)
  have hdelta (b : Fin r) :
      (∑ u : Word (r - 1) s, row u * evaluation M u b) = if b = a then 1 else 0 := by
    simp only [row, evaluation, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j c => coeff j c * signature M b c)]
    simp_rw [hlinear]
    split_ifs with hba
    · subst b
      exact Finset.prod_eq_one fun j _ => div_self (sub_ne_zero.mpr (hc j))
    · obtain ⟨j, hj⟩ := other.surjective ⟨b, hba⟩
      have hb : (other j : Fin r) = b := congrArg Subtype.val hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hb, sub_self, zero_div])
  have hl (z : Fin r → ℝ) :
      (∑ u : Word (r - 1) s, row u * (evalMatrix M (r - 1)).mulVec z u) = z a := by
    simp only [Matrix.mulVec, dotProduct, evalMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc (row _) (evaluation M _ _),
      ← Finset.sum_mul, hdelta, ite_mul, one_mul, zero_mul]
    simp
  rw [← hl x, hxy, hl y]

end

end ColouredEdges
