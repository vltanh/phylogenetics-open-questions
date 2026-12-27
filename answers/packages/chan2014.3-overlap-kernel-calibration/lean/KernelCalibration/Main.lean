import KernelCalibration.Overlap

noncomputable section
namespace KernelCalibration

theorem lag_degree (L i a : ℕ) (hi : i+a+1 < L) : degree (lagWord L i a) = 2 := by
  have h : (Finset.univ.filter fun z => lagWord L i a z ≠ 0) =
      {⟨i, by omega⟩, ⟨i+a+1, hi⟩} := by
    apply Finset.ext
    intro j
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff,lagWord]
    split_ifs <;> norm_num <;> tauto
  have hne : (⟨i,by omega⟩ : Fin L) ≠ ⟨i+a+1,hi⟩ := by simp [Fin.ext_iff]; omega
  simp [degree, h, hne]

theorem lag_embedding {L k : ℕ} (h : k ≤ L) (a : Fin (k-1)) (i : Fin (L-k+1)) :
    embed h i (lagWord k 0 a.val) = lagWord L i.val a.val := by
  have := a.isLt
  funext j
  simp only [embed, lagWord]
  split_ifs <;> first | rfl | omega

theorem lag_projection {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x : Word L) (a : Fin (k-1)) :
    lagProjection h r x a = ∑ i : Fin (L-k+1), character (lagWord L i.val a.val) x := by
  let v := lagWord k 0 a.val
  have hdeg : degree v = 2 := lag_degree _ _ _ (by omega)
  have hc : coefficient (convolutionProfile h (ball r) x) v =
      coefficient (ball r) v * ∑ i : Fin (L-k+1), character v (window h i x) := by
    have he : convolutionProfile h (ball r) x = fun z => ∑ b : Word k,
        (coefficient (ball r) b * ∑ i : Fin (L-k+1), character b (window h i x)) * character b z :=
      funext (convolution_profile_expansion h (ball r) x)
    rw [he]
    simp only [coefficient_sum, coefficient_mul, coefficient_character]
    simp
  have hv : ballEigenvalue r v = krawtchoukBall k r 2 := by
    rw [ball_eigenvalue_krawtchouk,hdeg]
  unfold coefficient average at hc
  change _ / mass k = ballEigenvalue r v / mass k * _ at hc
  rw [div_mul_eq_mul_div] at hc
  have hh := (div_eq_div_iff (mass_ne_zero k) (mass_ne_zero k)).mp hc
  apply mul_right_cancel₀ (mass_ne_zero k) at hh
  rw [hv] at hh
  unfold lagProjection
  rw [show lagWord k 0 a.val = v from rfl, hh, mul_div_cancel_left₀ _ hr]
  apply Finset.sum_congr rfl
  intro i _
  rw [← embed_character, show v = lagWord k 0 a.val from rfl, lag_embedding]

theorem projected_eq {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x y : Word L) : projectedScore h r x y = lagScore k x y := by
  simp only [projectedScore, lag_projection h r hr, lagScore, lagTotal, Fintype.sum_prod_type,
    lagTerm, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem radius_one_lag (k : ℕ) (hk : 2 ≤ k) : krawtchoukBall k 1 2 ≠ 0 := by
  norm_num [krawtchoukBall, Finset.sum_range_succ]
  by_cases h : k = 2
  · subst k; norm_num
  · have hl : (1:ℝ) ≤ ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k-2 by omega)
    linarith

theorem joint_character {L : ℕ} (ρ : ℝ) (a b : Word L) :
    joint ρ (fun x y => character a x * character b y) =
      if a = b then ρ ^ degree a else 0 := by
  have hf : (fun x => ∑ y, wordTransition ρ x y * (character a x * character b y)) =
      fun x => ρ ^ degree b * (character a x * character b x) := by
    funext x
    rw [mul_left_comm, ← noise_character, noise, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [joint, hf, average_mul]
  change ρ ^ degree b * coefficient (character a) b = _
  rw [coefficient_character]
  split_ifs with hh <;> simp_all

theorem lag_mean {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (u : Triple L k) :
    joint ρ (lagTerm u) = lagMean ρ u := by
  rcases u with ⟨a,i,j⟩
  unfold lagTerm lagMean
  dsimp only
  rw [joint_character, lag_degree L i.val a.val (by omega)]
  have := a.isLt
  by_cases h' : i = j
  · simp [h']
  have hn : lagWord L i.val a.val ≠ lagWord L j.val a.val := by
    intro he
    have ht := congrFun he ⟨i.val, by omega⟩
    simp [lagWord, show i.val ≠ j.val from fun hij => h' (Fin.ext hij)] at ht
    split at ht <;> norm_num at ht
  simp [h', hn]

theorem joint_pair {L : ℕ} (ρ : ℝ) (a b c d : Word L) :
    joint ρ (fun x y => (character a x * character b y) * (character c x * character d y)) =
      if wordXor a c = wordXor b d then ρ ^ degree (wordXor a c) else 0 := by
  rw [← joint_character]
  congr 1
  funext x y
  rw [character_symmetric (wordXor _ _), character_symmetric (wordXor _ _),
    word_xor_character, word_xor_character, character_symmetric x a,
    character_symmetric x c,character_symmetric y b,character_symmetric y d]
  ring

theorem start_plane (L i a : ℕ) (z : Fin L) :
    (lagWord L i a z).val % 2 = if z.val = i then 1 else 0 := by
  unfold lagWord
  split_ifs <;> decide

theorem end_plane (L i a : ℕ) (z : Fin L) :
    (lagWord L i a z).val / 2 = if z.val = i+a+1 then 1 else 0 := by
  unfold lagWord
  split_ifs <;> first | decide | omega

theorem bit_plane (p q : Base) :
    ((baseXor p q).val % 2 = 0 ↔ p.val % 2 = q.val % 2) ∧
    ((baseXor p q).val / 2 = 0 ↔ p.val / 2 = q.val / 2) := by
  fin_cases p <;> fin_cases q <;> decide

theorem unordered_pair (i j u v L : ℕ) (h : i ≠ j) (hi : i < L) (hj : j < L)
    (hf : ∀ z : Fin L, ((if z.val = i then 1 else 0 : ℕ) = (if z.val = u then 1 else 0)) ↔
      ((if z.val = j then 1 else 0 : ℕ) = (if z.val = v then 1 else 0))) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  have h1 := hf ⟨i,hi⟩
  have h2 := hf ⟨j,hj⟩
  simp only [h, Ne.symm h, ↓reduceIte] at h1 h2
  grind

theorem lag_coincidence (L i j a u v b : ℕ)
    (hi : i+a+1 < L) (hj : j+a+1 < L) (h : i ≠ j)
    (he : wordXor (lagWord L i a) (lagWord L u b) =
      wordXor (lagWord L j a) (lagWord L v b)) :
    a = b ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  have hs : (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
    apply unordered_pair i j u v L h (by omega) (by omega)
    intro z
    have h1 := congrArg (fun p : Base => p.val % 2 = 0) (congrFun he z)
    simp only [wordXor, (bit_plane _ _).1, start_plane] at h1
    exact Iff.of_eq h1
  refine ⟨?_, hs⟩
  have ht : (i+a+1 = u+b+1 ∧ j+a+1 = v+b+1) ∨
      (i+a+1 = v+b+1 ∧ j+a+1 = u+b+1) := by
    apply unordered_pair _ _ _ _ L (by omega) hi hj
    intro z
    have h1 := congrArg (fun p : Base => p.val / 2 = 0) (congrFun he z)
    simp only [wordXor, (bit_plane _ _).2, end_plane] at h1
    exact Iff.of_eq h1
  omega

theorem disjoint_lags (L i a u b : ℕ) (hi : i+a+1 < L) (hu : u+b+1 < L)
    (h1 : i ≠ u) (h2 : i+a+1 ≠ u) (h3 : i ≠ u+b+1) (h4 : i+a+1 ≠ u+b+1) :
    degree (wordXor (lagWord L i a) (lagWord L u b)) = 4 := by
  let p : Fin L := ⟨i,by omega⟩
  let q : Fin L := ⟨i+a+1,hi⟩
  let r : Fin L := ⟨u,by omega⟩
  let s : Fin L := ⟨u+b+1,hu⟩
  have he : (Finset.univ.filter fun z => wordXor (lagWord L i a) (lagWord L u b) z ≠ 0) =
      {p,q,r,s} := by
    apply Finset.ext
    intro z
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      p,q,r,s, Fin.ext_iff]
    rw [ne_eq, wordXor, base_xor_zero_iff]
    unfold lagWord
    split_ifs <;> first | omega | (norm_num; omega)
  have hpq : p ≠ q := by simp [p,q,Fin.ext_iff];omega
  have hrs : r ≠ s := by simp [r,s,Fin.ext_iff];omega
  have hpr : p ≠ r := fun h => h1 (congrArg Fin.val h)
  have hps : p ≠ s := fun h => h3 (congrArg Fin.val h)
  have hqr : q ≠ r := fun h => h2 (congrArg Fin.val h)
  have hqs : q ≠ s := fun h => h4 (congrArg Fin.val h)
  simp [degree, he, hpq, hrs, hpr, hps, hqr, hqs]

theorem lag_covariance {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (u v : Triple L k) :
    joint ρ (fun x y => lagTerm u x y * lagTerm v x y) ≤
      lagMean ρ u * lagMean ρ v + lagBudget v u := by
  have bound : joint ρ (fun x y => lagTerm u x y * lagTerm v x y) ≤ 1 := by
    unfold lagTerm
    rw [joint_pair]
    split
    · exact pow_le_one₀ h0 h1
    · norm_num
  have hm : 0 ≤ lagMean ρ u * lagMean ρ v := by
    unfold lagMean
    split_ifs <;> positivity
  have hb : 0 ≤ lagBudget v u := by
    unfold lagBudget collision
    split_ifs <;> norm_num
  rcases u with ⟨a,i,j⟩
  rcases v with ⟨b,p,q⟩
  have ha := a.isLt
  have hb' := b.isLt
  by_cases hij : i = j
  · subst j
    by_cases hpq : p = q
    · subst q
      by_cases hs : i.val ≠ p.val ∧ i.val+a.val+1 ≠ p.val ∧ i.val ≠ p.val+b.val+1 ∧
          i.val+a.val+1 ≠ p.val+b.val+1
      · obtain ⟨hs₁,hs₂,hs₃,hs₄⟩ := hs
        apply le_trans _ (le_add_of_nonneg_right hb)
        simp only [lagTerm, joint_pair, lagMean, ite_true,
          disjoint_lags L i.val a.val p.val b.val (by omega) (by omega) hs₁ hs₂ hs₃ hs₄]
        exact le_of_eq (by ring)
      · refine bound.trans (le_add_of_nonneg_of_le hm ?_)
        simp only [lagBudget, and_self, ite_true, collision]
        split_ifs <;> norm_num
        omega
    · have hn : wordXor (lagWord L i.val a.val) (lagWord L p.val b.val) ≠
          wordXor (lagWord L i.val a.val) (lagWord L q.val b.val) := by
        intro he
        have hc : ∀ z, lagWord L p.val b.val z = lagWord L q.val b.val z := by
          intro z
          have ht := congrFun he z
          have hx : ∀ A B C : Base, baseXor A B = baseXor A C → B = C := by decide
          exact hx _ _ _ ht
        have ht := hc ⟨p.val,by omega⟩
        simp [lagWord, show p.val ≠ q.val from fun heq => hpq (Fin.ext heq)] at ht
        split at ht <;> norm_num at ht
      simp only [lagTerm, joint_pair, ite_eq_right hn]
      exact add_nonneg hm hb
  · simp only [lagTerm, joint_pair]
    split
    next he =>
      have hc := lag_coincidence L i.val j.val a.val p.val q.val b.val (by omega)
        (by omega) (fun he => hij (Fin.ext he)) he
      have heq : a = b := Fin.ext hc.1
      subst b
      refine le_trans (pow_le_one₀ h0 h1) (le_add_of_nonneg_of_le hm ?_)
      rcases hc.2 with ⟨hip,hjq⟩|⟨hiq,hjp⟩
      · have := Fin.ext hip
        have := Fin.ext hjq
        subst_vars
        simp [lagBudget,hij]
      · have := Fin.ext hiq
        have := Fin.ext hjp
        subst_vars
        simp [lagBudget,hij, Ne.symm hij]
    next => exact add_nonneg hm hb

theorem collision_sum (N i a : ℕ) :
    ∑ j : Fin N, collision i (j.val+a) ≤ 1 := by
  by_cases h : ∃ j : Fin N, i = j.val+a
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [collision,hj]
    · intro u _ hu
      rw [collision, ite_eq_right (by omega)]
  · push Not at h
    simp [collision,h]

theorem budget_row {L k : ℕ} (u : Triple L k) :
    ∑ v : Triple L k, lagBudget v u ≤
      2 + if u.2.1 = u.2.2 then ((k-1 : ℕ) : ℝ)*4 else 0 := by
  rcases u with ⟨a,i,j⟩
  simp only [lagBudget, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst j
    rw [show (1:ℝ) + 1 = 2 by norm_num, ite_eq_left rfl]
    apply add_le_add_right
    rw [Fintype.sum_prod_type]
    rw [show ((k-1:ℕ) : ℝ)*4 = ∑ _ : Fin (k-1), (4:ℝ) by simp]
    apply Finset.sum_le_sum
    intro b _
    rw [Fintype.sum_prod_type]
    simp only [eq_self, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib]
    have hc (l : ℕ) : ∑ p : Fin (L-k+1), collision l p.val ≤ 1 := by
      simpa using collision_sum (L-k+1) l 0
    have hd (l : ℕ) : ∑ p : Fin (L-k+1), collision l (p.val+b.val+1) ≤ 1 := by
      simpa only [Nat.add_assoc] using collision_sum (L-k+1) l (b.val+1)
    linarith [hc i.val, hc (i.val+a.val+1), hd i.val, hd (i.val+a.val+1)]
  · simp [hij]
    norm_num

theorem joint_sum {L : ℕ} {ι : Type*} [Fintype ι] (ρ : ℝ)
    (f : ι → Word L → Word L → ℝ) :
    joint ρ (fun x y => ∑ i, f i x y) = ∑ i, joint ρ (f i) := by
  unfold joint
  simp only [Finset.mul_sum]
  have h (x : Word L) : (∑ y, ∑ i, wordTransition ρ x y * f i x y) =
      ∑ i, ∑ y, wordTransition ρ x y * f i x y := Finset.sum_comm
  simp_rw [h]
  exact average_sum _

theorem joint_div {L : ℕ} (ρ : ℝ) (f : Word L → Word L → ℝ) (a : ℝ) :
    joint ρ (fun x y => f x y / a) = joint ρ f / a := by
  simp only [joint, average, ← mul_div_assoc, ← Finset.sum_div]
  ring

theorem joint_center {L : ℕ} (ρ : ℝ) (f : Word L → Word L → ℝ) (a : ℝ) :
    joint ρ (fun x y => (f x y - a)^2) =
      joint ρ (fun x y => f x y ^ 2) - 2*a * joint ρ f + a^2 := by
  have hh : ∀ x : Word L, (∑ y, wordTransition ρ x y * (f x y - a)^2) =
      (∑ y, wordTransition ρ x y * f x y ^ 2) -
      2*a * (∑ y, wordTransition ρ x y * f x y) + a^2 := by
    intro x
    conv_rhs =>
      rhs
      rw [← one_mul (a^2), ← word_transition_sum ρ x]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : (∑ _ : Word L, a^2) = mass L * a^2 := by
    simp [mass, Word, Base]
  simp only [joint, average, hh, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum,hc]
  field_simp

theorem sum_lag_mean (L k : ℕ) (ρ : ℝ) :
    ∑ u : Triple L k, lagMean ρ u =
      ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ) * ρ^2 := by
  simp only [Fintype.sum_prod_type, lagMean, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_lag_budget (L k : ℕ) :
    ∑ u : Triple L k, ∑ v : Triple L k, lagBudget v u ≤
      2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ) := by
  apply le_trans (Finset.sum_le_sum fun u _ => budget_row u)
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Triple, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem lag_expectation {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (ρ : ℝ) :
    joint ρ (lagScore k (L := L)) = ρ^2 := by
  have h1 : (0:ℝ) < ((k-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k-1)
  have h2 : (0:ℝ) < ((L-k+1 : ℕ) : ℝ) := by positivity
  unfold lagScore lagTotal
  rw [joint_div, joint_sum]
  simp_rw [lag_mean h, sum_lag_mean]
  field_simp

theorem lag_second {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y : Word L => (lagTotal k x y)^2) ≤
      (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ) * ρ^2)^2 +
      (2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ)) := by
  have hm : (fun x y : Word L => (lagTotal k x y)^2) =
      fun x y => ∑ u : Triple L k, ∑ v : Triple L k, lagTerm u x y * lagTerm v x y := by
    funext x y
    rw [lagTotal, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hm]
  simp_rw [joint_sum]
  apply le_trans (Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun v _ => lag_covariance h ρ h0 h1 u v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_lag_mean]
  rw [sq (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ) * ρ^2)]
  exact add_le_add le_rfl (sum_lag_budget L k)

theorem projected_mse {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y => (projectedScore h r x y - ρ^2)^2) ≤
      2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ) := by
  have hm : (0:ℝ) < ((k-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k-1)
  have hn : (0:ℝ) < ((L-k+1 : ℕ) : ℝ) := by positivity
  simp_rw [projected_eq h r hr]
  rw [joint_center, lag_expectation h hk]
  unfold lagScore
  simp_rw [div_pow]
  rw [joint_div]
  have hh := lag_second h ρ h0 h1
  refine le_trans (add_le_add (sub_le_sub (div_le_div_of_nonneg_right hh (sq_nonneg _)) le_rfl) le_rfl) ?_
  exact le_of_eq (by field_simp; ring)

theorem root_bound (z ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (clippedRoot z - ρ)^2 ≤ |z - ρ^2| := by
  have hp : 0 ≤ clippedRoot z := Real.sqrt_nonneg _
  have hr : clippedRoot z ^ 2 = max 0 (min 1 z) := Real.sq_sqrt (by exact le_max_left _ _)
  have hg : (clippedRoot z - ρ)^2 ≤ |clippedRoot z ^ 2 - ρ^2| := by
    rcases le_total ρ (clippedRoot z) with h|h
    · exact le_trans (by nlinarith : _ ≤ clippedRoot z ^ 2 - ρ^2) (le_abs_self _)
    · exact le_trans (by nlinarith : _ ≤ -(clippedRoot z ^ 2 - ρ^2)) (neg_le_abs _)
  refine hg.trans ?_
  rw [hr]
  by_cases hn : z ≤ 0
  · rw [min_eq_right (by linarith : z ≤ 1), max_eq_left hn, zero_sub, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
    exact le_trans (by linarith : _ ≤ -(z - ρ^2)) (neg_le_abs _)
  by_cases hu : 1 ≤ z
  · rw [min_eq_left hu, max_eq_right (by norm_num : (0:ℝ) ≤ 1), abs_of_nonneg (by nlinarith : 0 ≤ 1-ρ^2)]
    exact le_trans (by linarith : _ ≤ z - ρ^2) (le_abs_self _)
  rw [min_eq_right (le_of_not_ge hu), max_eq_right (le_of_not_ge hn)]

theorem joint_mono {L : ℕ} (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (f g : Word L → Word L → ℝ) (h : ∀ x y, f x y ≤ g x y) :
    joint ρ f ≤ joint ρ g := by
  unfold joint average
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) ?_) (mass_pos _).le
  exact Finset.prod_nonneg fun _ _ => transition_nonnegative h0 h1 _ _

theorem risk_bound {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    lagRisk h r ρ ε ≤ (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / ε^4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (projected_mse h hk r hr ρ h0 h1) (by positivity : 0 ≤ ε^4))
  rw [← joint_div]
  apply joint_mono ρ h0 h1
  intro x y
  split
  next hb =>
    have hc : ε^2 ≤ |projectedScore h r x y - ρ^2| := (pow_le_pow_left₀ he.le hb 2).trans
      (by rw [sq_abs]; exact root_bound _ _ h0 h1)
    have hf := pow_le_pow_left₀ (sq_nonneg ε) hc 2
    rw [sq_abs, ← pow_mul] at hf
    exact (one_le_div (by positivity)).mpr hf
  next => positivity

theorem estimator_consistent (L k r : ℕ → ℕ) (h : ∀ m, k m ≤ L m)
    (hk : ∀ m, 2 ≤ k m) (hr : ∀ m, krawtchoukBall (k m) (r m) 2 ≠ 0)
    (hm : Filter.Tendsto (fun m => k m - 1) Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m => L m - k m + 1) Filter.atTop Filter.atTop)
    (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    Filter.Tendsto (fun m => lagRisk (h m) (r m) ρ ε) Filter.atTop (nhds 0) := by
  have hlow (m : ℕ) : 0 ≤ lagRisk (h m) (r m) ρ ε := by
    refine le_trans (b := joint ρ (fun _ _ : Word (L m) => 0)) ?_ ?_
    · simp [joint,average]
    · apply joint_mono ρ h0 h1
      intro x y
      split <;> norm_num
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hu := ((hc.const_div_atTop (2:ℝ)).add (hd.const_div_atTop (4:ℝ))).div_const (ε^4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ hlow
    (fun m => risk_bound (h m) (hk m) (r m) (hr m) ρ ε h0 h1 he)
  simpa [Function.comp_def] using hu

theorem lag_character {L : ℕ} (i a : ℕ) (hi : i+a+1 < L) (x : Word L) :
    character (lagWord L i a) x =
      baseSign 1 (x ⟨i,by omega⟩) * baseSign 2 (x ⟨i+a+1,hi⟩) := by
  let p : Fin L := ⟨i,by omega⟩
  let q : Fin L := ⟨i+a+1,hi⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]; omega
  unfold character
  rw [← Finset.prod_subset (Finset.subset_univ ({p,q} : Finset (Fin L)))]
  · rw [Finset.prod_pair hpq]
    have hne : i+a+1 ≠ i := by omega
    simp [p,q,lagWord,hne]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, p, q, Fin.ext_iff, not_or] at hj
    simp [lagWord,hj.1,hj.2]

theorem projected_mean {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) :
    joint ρ (projectedScore h r) = ρ^2 := by
  have heq : projectedScore h r = lagScore k :=
    funext fun x => funext fun y => projected_eq h r hr x y
  rw [heq, lag_expectation h hk]

theorem projected_tail {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ δ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hd : 0 < δ) :
    joint ρ (fun x y => if δ ≤ |projectedScore h r x y - ρ^2| then 1 else 0) ≤
      (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / δ^2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (projected_mse h hk r hr ρ h0 h1) (sq_nonneg δ))
  rw [← joint_div]
  apply joint_mono ρ h0 h1
  intro x y
  split
  next hb =>
    have hc := pow_le_pow_left₀ hd.le hb 2
    rw [sq_abs] at hc
    exact (one_le_div (by positivity)).mpr hc
  next => positivity

end KernelCalibration
