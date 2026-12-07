module

public import UniformCutset.Core

@[expose] public section

open scoped BigOperators

namespace UniformCutset

private theorem pi_total : ∑ j, pi j = 1 := by
  norm_num [pi]

private theorem reset_channel {A : Type} [Fintype A] [DecidableEq A] {h : ℝ} {nu : A → ℝ}
    (hh : 0 ≤ h ∧ h ≤ 1) (nonnegative : ∀ i, 0 ≤ nu i) (total : ∑ i, nu i = 1) :
    IsChannel (reset h nu) := by
  constructor
  · intro i j
    unfold reset
    exact add_nonneg (mul_nonneg hh.1 (by split <;> norm_num))
      (mul_nonneg (sub_nonneg.mpr hh.2) (nonnegative j))
  · intro i
    simp [reset, Finset.sum_add_distrib, ← Finset.mul_sum, total]

private theorem theta_range : 0 ≤ theta ∧ theta ≤ 1 := by
  constructor
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · unfold theta
    apply (div_le_one (Real.sqrt_pos.2 (by norm_num))).mpr
    norm_num [Real.le_sqrt]

private theorem theta_squared : theta ^ 2 = 1 / 2 := by
  rw [theta, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem uniform_combine (h : ℝ) (v : Vector) (i : State) :
    (∑ j, uniformBoundary h i j * v j) = h * v i + (1 - h) * (∑ j, v j) / 5 := by
  simp only [uniformBoundary, reset, pi, add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · simp
  · rw [← Finset.mul_sum]
    ring

theorem critical_spectrum (v : Vector) (centered : (∑ i, v i) = 0) :
    IsChannel edge ∧ theta ^ 2 = 1 / 2 ∧
      ∀ i, (∑ j, edge i j * v j) = theta * v i := by
  refine ⟨reset_channel theta_range (by intro; norm_num [pi]) pi_total, theta_squared, ?_⟩
  intro i
  rw [edge, uniform_combine, centered]
  ring

theorem erasure_garble (h : ℝ) (_hh : 0 ≤ h ∧ h ≤ 1) :
    IsChannel erasureToUniform ∧
      compose (eraseBoundary h) erasureToUniform = uniformBoundary h := by
  constructor
  · constructor
    · rintro (_|i) j <;> simp [erasureToUniform, pi]
      split <;> norm_num
    · rintro (_|i)
      · exact pi_total
      · simp [erasureToUniform]
  · funext i j
    simp [compose, Fintype.sum_option, eraseBoundary, erasureToUniform,
      uniformBoundary, reset, mul_ite]
    by_cases hi : i = j <;> simp [hi, add_comm]

private theorem nu_le_one (nu : State → ℝ) (nonnegative : ∀ i, 0 ≤ nu i)
    (total : ∑ i, nu i = 1) (j : State) : nu j ≤ 1 := by
  rw [← total]
  exact Finset.single_le_sum (fun i _ => nonnegative i) (Finset.mem_univ _)

theorem arbitrary_reset_garble (h : ℝ) (nu : State → ℝ) (hh : 0 ≤ h ∧ h ≤ 1)
    (nonnegative : ∀ i, 0 ≤ nu i) (total : (∑ i, nu i) = 1) :
    IsChannel (diffuseNonuniform h nu) ∧
      compose (reset h nu) (diffuseNonuniform h nu) = uniformBoundary (h / 5) := by
  constructor
  · constructor
    · intro i j
      have nb : (1 - h) * nu j ≤ (1 - h) * 1 :=
        mul_le_mul_of_nonneg_left (nu_le_one nu nonnegative total j) (by linarith [hh.2])
      unfold diffuseNonuniform pi
      split <;> linarith [hh.1]
    · intro i
      simp only [diffuseNonuniform, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, pi_total, total]
      simp
      ring
  · funext i j
    have coeff (a : State) : diffuseNonuniform h nu a j =
        (1 / 5 : ℝ) * (if a = j then 1 else 0) +
          ((1 - h / 5) * pi j - (1 - h) / 5 * nu j) := by
      unfold diffuseNonuniform
      ring
    let c := (1 - h / 5) * pi j - (1 - h) / 5 * nu j
    have row : ∑ b, reset h nu i b = 1 := (reset_channel hh nonnegative total).2 i
    change (∑ b, reset h nu i b * diffuseNonuniform h nu b j) = _
    simp only [coeff, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, row, one_mul]
    have selected : (∑ b, reset h nu i b * ((1 / 5 : ℝ) * (if b = j then 1 else 0))) =
        reset h nu i j / 5 := by
      simp [mul_ite, div_eq_mul_inv]
    rw [selected]
    change reset h nu i j / 5 + c = _
    simp only [c, uniformBoundary, reset]
    ring

private theorem marginal_total {O : Type} [Fintype O] {K : Channel State O}
    (valid : IsChannel K) : ∑ o, marginal K o = 1 := by
  unfold marginal
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [valid.2]

private theorem marginal_nonnegative {O : Type} [Fintype O] {K : Channel State O}
    (valid : IsChannel K) (o : O) : 0 ≤ marginal K o := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => valid.1 i o) (by norm_num)

private theorem base_below_five_marginal {O : Type} [Fintype O] {K : Channel State O}
    (valid : IsChannel K) (i : State) (o : O) : K i o ≤ 5 * marginal K o := by
  have h : K i o ≤ ∑ j, K j o :=
    Finset.single_le_sum (fun j _ => valid.1 j o) (Finset.mem_univ _)
  unfold marginal
  linarith

private theorem marginal_hide {O : Type} [Fintype O] (K : Channel State O) (r : ℝ) (o : O) :
    marginal (hideReplacement K r) o = marginal K o := by
  have mixed : (∑ i : State, (r * K i o + (1-r) * marginal K o)) =
      r * (5 * marginal K o) + 5 * ((1-r) * marginal K o) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h : (∑ i : State, K i o) = 5 * marginal K o := by
      unfold marginal
      ring
    simp [h, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold marginal at ⊢
  change (∑ i : State, (r * K i o + (1-r) * marginal K o)) / 5 = _
  rw [mixed]
  have h : (∑ i : State, K i o) = 5 * marginal K o := by unfold marginal; ring
  rw [h]
  ring

private theorem deviation_hide {O : Type} [Fintype O] (K : Channel State O) (r : ℝ) (o : O) :
    deviation (hideReplacement K r) o = fun i => r * deviation K o i := by
  funext i
  simp only [deviation, marginal_hide]
  by_cases h : marginal K o = 0
  · simp [h]
  · simp only [h, ite_false, hideReplacement]
    field_simp
    ring

private theorem square_scale (r : ℝ) (v : Vector) :
    squaredSize (fun i => r * v i) = r ^ 2 * squaredSize v := by
  simp only [squaredSize, meanInner]
  simp_rw [show ∀ i, (r * v i) * (r * v i) = r^2 * (v i * v i) by intro; ring]
  rw [← Finset.mul_sum]
  ring

theorem hidden_replacement {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (∃ G : Channel O O, IsChannel G ∧ compose K G = hideReplacement K r) ∧
    symmetric (hideReplacement K r) ∧
    variance (hideReplacement K r) = r ^ 2 * variance K ∧
    fourthMoment (hideReplacement K r) = r ^ 4 * fourthMoment K := by
  classical
  constructor
  · refine ⟨reset r (marginal K), reset_channel hr (marginal_nonnegative valid)
      (marginal_total valid), ?_⟩
    funext i o
    simp only [compose, reset, hideReplacement, mul_add, Finset.sum_add_distrib]
    have select : (∑ b, K i b * (r * if b = o then 1 else 0)) = r * K i o := by
      simp [mul_ite, mul_comm]
    rw [select, ← Finset.sum_mul, valid.2, one_mul]
  · refine ⟨?_, ?_, ?_⟩
    · intro e f
      simp only [marginal_hide, deviation_hide]
      exact sym e (fun v => f (fun i => r * v i))
    · unfold variance
      simp only [marginal_hide, deviation_hide, square_scale]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring
    · unfold fourthMoment
      simp only [marginal_hide, deviation_hide, square_scale]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring

private theorem boundary_marginal (h : ℝ) (o : State) :
    marginal (uniformBoundary h) o = 1 / 5 := by
  simp [marginal, uniformBoundary, reset, pi, Finset.sum_add_distrib, nsmul_eq_mul]
  ring

private theorem boundary_deviation (h : ℝ) (o i : State) :
    deviation (uniformBoundary h) o i = if i = o then 4*h else -h := by
  rw [deviation]
  simp only [boundary_marginal]
  norm_num
  unfold uniformBoundary reset pi
  split <;> ring

private theorem boundary_square (h : ℝ) (o : State) :
    squaredSize (deviation (uniformBoundary h) o) = 4*h^2 := by
  simp only [squaredSize, meanInner, boundary_deviation]
  have each (i : State) : (if i = o then 4*h else -h) * (if i = o then 4*h else -h) =
      (if i = o then 15*h^2 else 0) + h^2 := by
    split <;> ring
  simp_rw [each]
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem boundary_moments (h : ℝ) (nonnegative : 0 ≤ h) (atMostOne : h ≤ 1) :
    IsChannel (uniformBoundary h) ∧ symmetric (uniformBoundary h) ∧
      variance (uniformBoundary h) = 4 * h ^ 2 ∧
      fourthMoment (uniformBoundary h) = (4 * h ^ 2) ^ 2 := by
  refine ⟨reset_channel ⟨nonnegative, atMostOne⟩ (by intro; norm_num [pi]) pi_total, ?_, ?_, ?_⟩
  · intro e f
    have perm (o : State) : (fun i => deviation (uniformBoundary h) o (e i)) =
        deviation (uniformBoundary h) (e.symm o) := by
      funext i
      simp only [boundary_deviation, ← Equiv.eq_symm_apply]
    simp only [perm, boundary_marginal]
    exact Equiv.sum_comp e.symm (fun o => (1/5 : ℝ) * f (deviation (uniformBoundary h) o))
  · simp [variance, boundary_marginal, boundary_square, Finset.sum_const, nsmul_eq_mul]
  · simp [fourthMoment, boundary_marginal, boundary_square, Finset.sum_const, nsmul_eq_mul]

private theorem transmit_eq {O : Type} [Fintype O] (K : Channel State O) :
    transmit K = hideReplacement K theta := by
  funext i o
  change (∑ j, uniformBoundary theta i j * K j o) = _
  rw [uniform_combine]
  unfold hideReplacement marginal
  ring

theorem unary_moments {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) :
    IsChannel (transmit K) ∧ symmetric (transmit K) ∧
      variance (transmit K) = variance K / 2 ∧
      fourthMoment (transmit K) = fourthMoment K / 4 := by
  have sc := hidden_replacement K valid sym theta theta_range
  have hp : theta^4 = 1 / 4 := by nlinarith [congrArg (fun x : ℝ => x^2) theta_squared]
  rw [transmit_eq]
  refine ⟨?_, sc.2.1, ?_, ?_⟩
  · constructor
    · intro i j
      exact add_nonneg (mul_nonneg theta_range.1 (valid.1 i j))
        (mul_nonneg (sub_nonneg.mpr theta_range.2) (marginal_nonnegative valid j))
    · intro i
      simp [hideReplacement, Finset.sum_add_distrib, ← Finset.mul_sum, valid.2,
        marginal_total valid]
  · rw [sc.2.2.1, theta_squared]
    ring
  · rw [sc.2.2.2, hp]
    ring

private theorem phase_next {L depth : ℕ} (less : phase L depth < L) :
    phase L (depth+1) = phase L depth + 1 := by
  unfold phase at *
  rw [Nat.add_mod]
  rw [Nat.mod_eq_of_lt (show 1 < L+1 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem phase_next_at_unary {L depth : ℕ} (exact : phase L depth = L) :
    phase L (depth+1) = 0 := by
  unfold phase at *
  rw [Nat.add_mod, exact]
  by_cases hl : L = 0
  · simp [hl]
  · rw [Nat.mod_eq_of_lt (show 1 < L+1 by omega)]
    simp

theorem phase_target_bounds (L depth : ℕ) (positive : 0 < L) {a : ℝ} (ha : 0 ≤ a) :
    a/2 ≤ target L a depth ∧ target L a depth ≤ a := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast positive
  have hphase : (phase L depth : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show phase L depth ≤ L from Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
  have leHalf : (phase L depth : ℝ) / (2*(L : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have nonneg : 0 ≤ (phase L depth : ℝ) / (2*(L : ℝ)) := by positivity
  unfold target
  constructor
  · calc
      a / 2 = a * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha
  · calc
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = a := mul_one a

theorem unary_phase_target (L depth : ℕ) (a : ℝ) (positive : 0 < L)
    (atUnary : phase L depth = L) : target L a (depth+1) / 2 = target L a depth := by
  have hL : (L : ℝ) ≠ 0 := by positivity
  simp only [target, phase_next_at_unary atUnary, atUnary, Nat.cast_zero, zero_div, sub_zero]
  field_simp
  ring

theorem binary_phase_target (L depth : ℕ) {a : ℝ} (ha : 0 < a)
    (longEnough : 64/a ≤ (L : ℝ)) (atBinary : phase L depth < L) :
    target L a (depth+1) ≤ target L a depth ∧
      target L a depth ≤ target L a (depth+1) + target L a (depth+1)^2/32 := by
  have hp : 0 < L := by omega
  have hL : 0 < (L : ℝ) := by exact_mod_cast hp
  have diff : target L a depth - target L a (depth+1) = a / (2*(L : ℝ)) := by
    simp only [target, phase_next atBinary, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have product : 64 ≤ (L : ℝ)*a := (div_le_iff₀ ha).mp longEnough
  have maxStep : a / (2*(L : ℝ)) ≤ a^2 / 128 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hp' := mul_nonneg ha.le (sub_nonneg.mpr product)
    nlinarith
  have bound := (phase_target_bounds L (depth+1) hp ha.le).1
  have squared : (a/2)^2 ≤ target L a (depth+1)^2 := by
    exact pow_le_pow_left₀ (by positivity) bound 2
  have low : 0 ≤ a/(2*(L : ℝ)) := by positivity
  constructor <;> linarith

theorem subcritical_branching_value (L : ℕ) :
    branchingValue L * theta ^ 2 < 1 := by
  have expo : (L : ℝ) / ((L : ℝ) + 1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) expo
  rw [Real.rpow_one] at h
  change branchingValue L < 2 at h
  rw [theta_squared]
  linarith

private theorem compose_channel {A B C : Type} [Fintype B] [Fintype C]
    {K : Channel A B} {G : Channel B C} (hk : IsChannel K) (hg : IsChannel G) :
    IsChannel (compose K G) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hk.1 i b) (hg.1 b j)
  · intro i
    simp only [compose]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hg.2, mul_one, hk.2]

private theorem compose_assoc {A B C D : Type} [Fintype B] [Fintype C]
    (F : Channel A B) (G : Channel B C) (H : Channel C D) :
    compose (compose F G) H = compose F (compose G H) := by
  funext i j
  simp only [compose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private def paired {A B C : Type} (K : Channel A B) (L : Channel A C) :
    Channel A (B × C) := fun i bc => K i bc.1 * L i bc.2

private def parallel {A B : Type} (G : Channel A A) (H : Channel B B) :
    Channel (A × B) (A × B) := fun ab p => G ab.1 p.1 * H ab.2 p.2

private theorem parallel_channel {A B : Type} [Fintype A] [Fintype B]
    {G : Channel A A} {H : Channel B B} (hg : IsChannel G) (hh : IsChannel H) :
    IsChannel (parallel G H) := by
  constructor
  · intro i j
    exact mul_nonneg (hg.1 i.1 j.1) (hh.1 i.2 j.2)
  · intro i
    simp [parallel, Fintype.sum_prod_type, ← Finset.mul_sum, hh.2, hg.2]

private theorem parallel_compose {Z A B : Type} [Fintype A] [Fintype B]
    (K : Channel Z A) (L : Channel Z B) (G : Channel A A) (H : Channel B B) :
    compose (paired K L) (parallel G H) = paired (compose K G) (compose L H) := by
  funext i j
  simp only [compose, Fintype.sum_prod_type, paired, parallel, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem join_garble {A B : Type} [Fintype A] [Fintype B]
    (K : Channel State A) (L : Channel State B) (G : Channel A A) (H : Channel B B) :
    compose (joinChildren K L) (parallel G H) =
      joinChildren (compose K G) (compose L H) := by
  change compose (paired (transmit K) (transmit L)) (parallel G H) =
    paired (transmit (compose K G)) (transmit (compose L H))
  rw [parallel_compose, transmit, transmit, transmit, transmit, compose_assoc, compose_assoc]

private theorem reduce_to_variance {O : Type} [Fintype O]
    (K : Channel State O) (valid : IsChannel K) (sym : symmetric K)
    (R x : ℝ) (hx : 0 < x ∧ x ≤ variance K)
    (moment : fourthMoment K ≤ R * variance K ^ 2) :
    ∃ G : Channel O O, IsChannel G ∧
      (let P := compose K G
       IsChannel P ∧ symmetric P ∧ variance P = x ∧ fourthMoment P ≤ R * x^2) := by
  have vpos : 0 < variance K := lt_of_lt_of_le hx.1 hx.2
  let r := Real.sqrt (x / variance K)
  have hratio : 0 ≤ x / variance K := div_nonneg hx.1.le vpos.le
  have factor : r^2 = x / variance K := Real.sq_sqrt hratio
  have range : 0 ≤ r ∧ r ≤ 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have ratioLe := (div_le_one vpos).mpr hx.2
    simpa [r] using Real.sqrt_le_sqrt ratioLe
  obtain ⟨⟨G,hG,eq⟩, symmetry, v, y⟩ := hidden_replacement K valid sym r range
  have scales : r^2 * variance K = x := by rw [factor, div_mul_cancel₀ _ vpos.ne']
  refine ⟨G,hG,compose_channel valid hG, ?_, ?_, ?_⟩
  · simpa only [eq] using symmetry
  · simpa only [eq, scales] using v
  · rw [eq,y]
    calc
      _ ≤ r^4 * (R * variance K^2) := mul_le_mul_of_nonneg_left moment (by positivity)
      _ = R * (r^2 * variance K)^2 := by ring
      _ = _ := by rw [scales]

set_option backward.isDefEq.respectTransparency false in
theorem phase_antichain (R delta a h : ℝ) (L : Nat) (depth : Nat) (cut : View)
    (Rlarge : 1 ≤ R) (gain : GainProperty R delta)
    (ha : 0 < a ∧ a ≤ delta ∧ a ≤ 4 * h ^ 2)
    (hh : 0 < h ∧ h ≤ 1)
    (longEnough : 64 / a ≤ (L : ℝ)) (hcut : IsCutset L depth cut) :
    ∃ G : Channel (cut.output State) (cut.output State), IsChannel G ∧
      (let K := compose (cut.observe (uniformBoundary h)) G
       IsChannel K ∧ symmetric K ∧ variance K = target L a depth ∧
         fourthMoment K ≤ R * (target L a depth) ^ 2) := by
  have hp : 0 < L := by
    by_contra! hl
    have zero : L = 0 := by omega
    have hpos : 0 < 64 / a := div_pos (by norm_num) ha.1
    simp [zero, not_le.mpr hpos] at longEnough
  have targetPos (d : ℕ) : 0 < target L a d :=
    lt_of_lt_of_le (half_pos ha.1) (phase_target_bounds L d hp ha.1.le).1
  induction hcut with
  | stop d =>
    obtain ⟨valid, sym, v, y⟩ := boundary_moments h hh.1.le hh.2
    have enough : target L a d ≤ variance (uniformBoundary h) := by
      rw [v]
      exact (phase_target_bounds L d hp ha.1.le).2.trans ha.2.2
    have controlled : fourthMoment (uniformBoundary h) ≤ R * variance (uniformBoundary h)^2 := by
      rw [v,y]
      exact le_mul_of_one_le_left (sq_nonneg _) Rlarge
    exact reduce_to_variance _ valid sym R _ ⟨targetPos d, enough⟩ controlled
  | @one d child atUnary below ih =>
    obtain ⟨G, hG, valid, sym, v, y⟩ := ih
    refine ⟨G, hG, ?_⟩
    have tc : compose ((View.one child).observe (uniformBoundary h)) G =
        transmit (compose (child.observe (uniformBoundary h)) G) :=
      compose_assoc edge (child.observe (uniformBoundary h)) G
    dsimp only
    rw [tc]
    obtain ⟨vld, symmetricOut, varianceOut, fourthOut⟩ := unary_moments _ valid sym
    have phaseEq := unary_phase_target L d a hp atUnary
    refine ⟨vld, symmetricOut, ?_, ?_⟩
    · rw [varianceOut,v,phaseEq]
    · rw [fourthOut, ← phaseEq]
      nlinarith
  | @two d left right atBinary hl hr ihl ihr =>
    obtain ⟨G, hG, lvalid, lsym, lv, ly⟩ := ihl
    obtain ⟨H, hH, rvalid, rsym, rv, ry⟩ := ihr
    let z := target L a (d+1)
    let K := compose (left.observe (uniformBoundary h)) G
    let P := compose (right.observe (uniformBoundary h)) H
    have upper := (phase_target_bounds L (d+1) hp ha.1.le).2
    obtain ⟨jvalid, jsym, jv, jy⟩ := gain K P z lvalid rvalid lsym rsym
      (targetPos (d+1)) (upper.trans ha.2.1) lv rv ly ry
    have vge := (binary_phase_target L d ha.1 longEnough atBinary).2.trans jv
    obtain ⟨J,hJ,final⟩ := reduce_to_variance (joinChildren K P) jvalid jsym R
      (target L a d) ⟨targetPos d, vge⟩ jy
    refine ⟨compose (parallel G H) J, compose_channel (parallel_channel hG hH) hJ, ?_⟩
    have tc : compose ((View.two left right).observe (uniformBoundary h))
        (compose (parallel G H) J) = compose (joinChildren K P) J := by
      change compose (joinChildren (left.observe _) (right.observe _)) _ = _
      exact (compose_assoc (joinChildren (left.observe (uniformBoundary h))
        (right.observe (uniformBoundary h))) (parallel G H) J).symm.trans
        (congrArg (fun M => compose M J) (join_garble _ _ _ _))
    simpa only [tc] using final

private theorem deviations_sum_zero {O : Type} [Fintype O] (K : Channel State O) (o : O) :
    ∑ i, deviation K o i = 0 := by
  by_cases hm : marginal K o = 0
  · simp [deviation, hm]
  · simp only [deviation, hm, ite_false, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have weighted : (∑ i, K i o) = 5 * marginal K o := by unfold marginal; ring
    rw [weighted]
    field_simp
    norm_num

private theorem deviation_range {O : Type} [Fintype O] {K : Channel State O}
    (valid : IsChannel K) (o : O) (i : State) :
    -1 ≤ deviation K o i ∧ deviation K o i ≤ 4 := by
  by_cases hm : marginal K o = 0
  · simp [deviation, hm]
  · have positive := lt_of_le_of_ne (marginal_nonnegative valid o) (Ne.symm hm)
    rw [deviation, ite_eq_right hm]
    have lo : 0 ≤ K i o / marginal K o := div_nonneg (valid.1 i o) positive.le
    have upper : K i o / marginal K o ≤ 5 :=
      (div_le_iff₀ positive).mpr (base_below_five_marginal valid i o)
    constructor <;> linarith

theorem symmetric_tv_bound {O : Type} [Fintype O] (K : Channel State O)
    (valid : IsChannel K) (sym : symmetric K) {i j : State} (distinct : i ≠ j) :
    variance K / 4 ≤ tv K i j := by
  let C (i j : State) := ∑ o, marginal K o * (deviation K o i * deviation K o j)
  have diag (i j : State) : C i i = C j j := by
    simpa [C] using (sym (Equiv.swap i j) (fun v => v i * v i)).symm
  have common (k : State) : variance K = C k k := by
    unfold variance squaredSize meanInner
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    change ((∑ i, C i i) / 5) = _
    simp_rw [diag _ k]
    norm_num [Finset.sum_const, nsmul_eq_mul]
  have off (k : State) (hk : k ≠ i) : C i k = C i j := by
    have same : Equiv.swap j k i = i :=
      Equiv.swap_apply_of_ne_of_ne distinct (Ne.symm hk)
    simpa [C, same] using (sym (Equiv.swap j k) (fun v => v i * v j))
  have rowZero : ∑ k, C i k = 0 := by
    simp only [C]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.mul_sum, deviations_sum_zero, mul_zero, Finset.sum_const_zero]
  have allOff : (∑ k ∈ Finset.univ.erase i, C i k) = 4 * C i j := by
    calc
      _ = ∑ k ∈ Finset.univ.erase i, C i j := Finset.sum_congr rfl fun k hk =>
        off k (Finset.ne_of_mem_erase hk)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem]
  have cov : C i j = -variance K / 4 := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset State) (fun k => C i k)
      (Finset.mem_univ i), allOff, ← common] at rowZero
    linarith
  have second : (∑ o, marginal K o * (deviation K o i - deviation K o j)^2) =
      (5/2 : ℝ) * variance K := by
    have expand (o : O) : marginal K o * (deviation K o i - deviation K o j)^2 =
        marginal K o * (deviation K o i * deviation K o i) +
          marginal K o * (deviation K o j * deviation K o j) -
          2 * (marginal K o * (deviation K o i * deviation K o j)) := by ring
    simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change C i i + C j j - 2 * C i j = _
    rw [← common, ← common, cov]
    ring
  have weightedAbs (o : O) :
      marginal K o * |deviation K o i - deviation K o j| = |K i o - K j o| := by
    have nonnegative := marginal_nonnegative valid o
    rw [← abs_of_nonneg nonnegative, ← abs_mul]
    by_cases zero : marginal K o = 0
    · have first : K i o = 0 := by linarith [valid.1 i o, base_below_five_marginal valid i o]
      have last : K j o = 0 := by linarith [valid.1 j o, base_below_five_marginal valid j o]
      simp [zero,first,last]
    · congr 1
      simp only [deviation, zero, ite_false]
      field_simp
      ring
  have bound (o : O) : marginal K o * (deviation K o i - deviation K o j)^2 ≤
      5 * |K i o - K j o| := by
    have ir := deviation_range valid o i
    have jr := deviation_range valid o j
    have dif : |deviation K o i - deviation K o j| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have point : (deviation K o i - deviation K o j)^2 ≤ 5 * |deviation K o i - deviation K o j| := by
      rw [← sq_abs, pow_two, mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left dif (abs_nonneg _)
    calc
      _ ≤ marginal K o * (5 * |deviation K o i - deviation K o j|) :=
        mul_le_mul_of_nonneg_left point (marginal_nonnegative valid o)
      _ = _ := by rw [mul_left_comm, weightedAbs o]
  have scaled : ((5/2 : ℝ) * variance K) ≤ 5 * (∑ o, |K i o - K j o|) := by
    rw [← second, Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => bound o
  unfold tv
  linarith

theorem tv_postprocess {A B : Type} [Fintype A] [Fintype B]
    (K : Channel State A) (G : Channel A B) (valid : IsChannel G) (i j : State) :
    tv (compose K G) i j ≤ tv K i j := by
  unfold tv
  apply div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    _ = ∑ b, |∑ a, (K i a - K j a) * G a b| := by
      simp [compose, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ b, ∑ a, |K i a - K j a| * G a b := by
      apply Finset.sum_le_sum
      intro b _
      simpa only [abs_mul, abs_of_nonneg (valid.1 _ b)] using
        (Finset.abs_sum_le_sum_abs (fun a => (K i a - K j a) * G a b) Finset.univ)
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, valid.2]

theorem periodic_separation_of_gain (R delta h : ℝ) (Rlarge : 1 ≤ R) (deltaPos : 0 < delta)
    (gain : GainProperty R delta) (positive : 0 < h) (atMostOne : h ≤ 1) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ branchingValue L * theta ^ 2 < 1 ∧
      separates L c (uniformBoundary h) := by
  let a := min delta (4*h^2)
  have ha : 0 < a ∧ a ≤ delta ∧ a ≤ 4*h^2 :=
    ⟨lt_min deltaPos (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨L, enough⟩ := exists_nat_gt (max 1 (64/a))
  have positive' : 1 < (L : ℝ) := (le_max_left _ _).trans_lt enough
  have lp : 0 < L := by
    exact_mod_cast (show 0 < (L : ℝ) by linarith)
  have lp' : 64/a ≤ (L : ℝ) := (le_max_right _ _).trans enough.le
  refine ⟨L, a/4, lp, div_pos ha.1 (by norm_num), subcritical_branching_value L, ?_⟩
  intro cut isCut i j distinct
  obtain ⟨G, hg, valid, symmetricAtRoot, varianceAtRoot, _⟩ :=
    phase_antichain R delta a h L 0 cut Rlarge gain ha ⟨positive,atMostOne⟩ lp' isCut
  have eq : target L a 0 = a := by simp [target,phase]
  calc
    a/4 = variance (compose (cut.observe (uniformBoundary h)) G) / 4 := by
      rw [varianceAtRoot, eq]
    _ ≤ tv (compose (cut.observe (uniformBoundary h)) G) i j :=
      symmetric_tv_bound _ valid symmetricAtRoot distinct
    _ ≤ _ := tv_postprocess _ G hg i j

end UniformCutset
