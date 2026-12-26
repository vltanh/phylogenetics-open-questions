import UstarQuintet.Splits

namespace UstarQuintet

theorem cat_coordinates (p : Parameters) :
    catX (caterpillar p) = p.x ∧ catY (caterpillar p) = p.y ∧
    catV (caterpillar p) = p.x*p.y^3 ∧
    catT (caterpillar p) = p.x*p.y^3*p.z^6 ∧
    catU (caterpillar p) = p.x*p.y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [catX, catY, catV, catT, catU, caterpillar] <;> ring

theorem caterpillar_inverse (p : Parameters) (hx : p.x ≠ 0) (hy : p.y ≠ 0) :
    catX (caterpillar p) = p.x ∧ catY (caterpillar p) = p.y ∧
    catZ6 (caterpillar p) = p.z^6 := by
  rcases cat_coordinates p with ⟨hX,hY,hV,hT,hU⟩
  refine ⟨hX,hY,?_⟩
  unfold catZ6
  rw [hT,hV]
  apply (div_eq_iff (mul_ne_zero hx (pow_ne_zero 3 hy))).2
  ring

theorem bal_coordinates (p : Parameters) :
    balX (balanced p) = p.x ∧
    balT (balanced p) = p.x*p.y^3*p.z ∧
    balU (balanced p) = p.x*p.y*p.z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [balX, balT, balU, balanced] <;> ring

theorem balanced_inverse (p : Parameters)
    (hx : p.x ≠ 0) (hy : p.y ≠ 0) (hz : p.z ≠ 0) :
    balX (balanced p) = p.x ∧ balY2 (balanced p) = p.y^2 ∧
    balZ2 (balanced p) = p.z^2 := by
  rcases bal_coordinates p with ⟨hX,hT,hU⟩
  refine ⟨hX,?_,?_⟩
  · unfold balY2
    rw [hT,hU]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero hx hy) hz)).2
    ring
  · unfold balZ2
    rw [hX,hT,hU]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 hx)
      (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 3 hy)) hz))).2
    ring

theorem pseudo_coordinates (p : Parameters) :
    pcA (pseudo p) = p.x*p.y + 2*p.x ∧
    pcB (pseudo p) = p.x*p.y + 2*p.y ∧
    pcDelta (pseudo p) = p.x-p.y := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [pcA, pcB, pcDelta, pseudo] <;> ring

theorem pseudo_pair_inverse (p : Parameters) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y) :
    pcX (pseudo p) = p.x ∧ pcY (pseudo p) = p.y := by
  rcases pseudo_coordinates p with ⟨hA,hB,hD⟩
  have hH : pcH (pseudo p) = p.x+p.y+2 := by
    unfold pcH
    rw [hD,hA,hB]
    have hr : (p.x-p.y)^2 + 2*(p.x*p.y+2*p.x) +
        2*(p.x*p.y+2*p.y)+4 = (p.x+p.y+2)^2 := by ring
    rw [hr, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  constructor <;> simp only [pcX, pcY, hH, hD] <;> ring

theorem pseudo_inverse (p : Parameters) (hx : 0 < p.x) (hy : 0 < p.y) :
    pcX (pseudo p) = p.x ∧ pcY (pseudo p) = p.y ∧
    pcZ6 (pseudo p) = p.z^6 := by
  rcases pseudo_pair_inverse p hx.le hy.le with ⟨hX,hY⟩
  refine ⟨hX,hY,?_⟩
  simp only [pcZ6, hX, hY]
  norm_num [pseudo]
  field_simp [ne_of_gt hx, ne_of_gt hy] <;> ring

theorem nonnegative_power_injective (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : ℕ) (hk : k ≠ 0) (h : a^k = b^k) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hp := pow_lt_pow_left₀ hab ha hk
    linarith
  · exact hab
  · have hp := pow_lt_pow_left₀ hab hb hk
    linarith

theorem caterpillar_injective (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h : caterpillar p = caterpillar q) : p = q := by
  rcases caterpillar_inverse p (ne_of_gt hp.1.1) (ne_of_gt hp.2.1.1) with ⟨hpx,hpy,hpz⟩
  rcases caterpillar_inverse q (ne_of_gt hq.1.1) (ne_of_gt hq.2.1.1) with ⟨hqx,hqy,hqz⟩
  have hx : p.x = q.x := by rw [←hpx,←hqx,h]
  have hy : p.y = q.y := by rw [←hpy,←hqy,h]
  have hzpow : p.z^6 = q.z^6 := by rw [←hpz,←hqz,h]
  have hz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 6
    (by norm_num) hzpow
  cases p
  cases q
  simp_all

theorem balanced_injective (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h : balanced p = balanced q) : p = q := by
  rcases balanced_inverse p (ne_of_gt hp.1.1) (ne_of_gt hp.2.1.1)
    (ne_of_gt hp.2.2.1) with ⟨hpx,hpy,hpz⟩
  rcases balanced_inverse q (ne_of_gt hq.1.1) (ne_of_gt hq.2.1.1)
    (ne_of_gt hq.2.2.1) with ⟨hqx,hqy,hqz⟩
  have hx : p.x = q.x := by rw [←hpx,←hqx,h]
  have hypow : p.y^2 = q.y^2 := by rw [←hpy,←hqy,h]
  have hzpow : p.z^2 = q.z^2 := by rw [←hpz,←hqz,h]
  have hy := nonnegative_power_injective p.y q.y hp.2.1.1.le hq.2.1.1.le 2
    (by norm_num) hypow
  have hz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 2
    (by norm_num) hzpow
  cases p
  cases q
  simp_all

theorem pseudo_injective (p q : Parameters) (hp : Positive p) (hq : Positive q)
    (h : pseudo p = pseudo q) : p = q := by
  rcases pseudo_inverse p hp.1.1 hp.2.1.1 with ⟨hpx,hpy,hpz⟩
  rcases pseudo_inverse q hq.1.1 hq.2.1.1 with ⟨hqx,hqy,hqz⟩
  have hx : p.x = q.x := by rw [←hpx,←hqx,h]
  have hy : p.y = q.y := by rw [←hpy,←hqy,h]
  have hzpow : p.z^6 = q.z^6 := by rw [←hpz,←hqz,h]
  have hz := nonnegative_power_injective p.z q.z hp.2.2.1.le hq.2.2.1.le 6
    (by norm_num) hzpow
  cases p
  cases q
  simp_all

theorem model_parameters_injective (r : Root) (p q : Parameters)
    (hp : Positive p) (hq : Positive q) (h : model r p = model r q) : p = q := by
  cases r with
  | a =>
    have he := congrArg reverseData h
    simp only [model, reverse_involution] at he
    exact caterpillar_injective p q hp hq he
  | b =>
    have he := congrArg swapDE (congrArg reverseData h)
    simp only [model, reverse_involution, swap_involution] at he
    exact caterpillar_injective p q hp hq he
  | c => exact pseudo_injective p q hp hq h
  | d =>
    have he := congrArg swapDE h
    simp only [model, swap_involution] at he
    exact caterpillar_injective p q hp hq he
  | e => exact caterpillar_injective p q hp hq h
  | ab =>
    have he := congrArg reverseData h
    simp only [model, reverse_involution] at he
    exact balanced_injective p q hp hq he
  | de => exact balanced_injective p q hp hq h

/-- Logarithmic conversion from a recovered exponential power to a length. -/
theorem length_from_power (t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    -Real.log ((Real.exp (-t))^k) / (k : ℝ) = t := by
  rw [Real.log_pow, Real.log_exp]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp [hkR] <;> ring

end UstarQuintet
