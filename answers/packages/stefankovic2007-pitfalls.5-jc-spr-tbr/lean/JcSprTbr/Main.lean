module

public import JcSprTbr.Defs

@[expose] public section

set_option autoImplicit false

namespace JcSprTbr

theorem star_positive (y : Pattern) : 0 < star y := by
  have h₅ : starWeights 5 = 0 := by norm_num [starWeights]
  have h₆ : starWeights 6 = 0 := by norm_num [starWeights]
  have hLeaf (i : Leaf) : starWeights (leafCoord i) = 1/8 := by
    simp [starWeights, leafCoord, i.isLt]
  have hJC (a b : State) : 0 < jc (1/8) a b := by
    unfold jc
    split <;> norm_num
  have hTerm (a b c : State) : 0 <
      ∏ i : Leaf, jc (1/8)
        (if i ∈ (cherryPair peakA).1 then b else if i ∈ (cherryPair peakA).2 then c else a) (y i) := by
    apply Finset.prod_pos
    intro i _
    exact hJC _ _
  have hZero (a b : State) : 0 ≤ jc 0 a b := by
    unfold jc
    split <;> norm_num
  unfold star treeLaw
  simp only [h₅, h₆, hLeaf]
  apply div_pos _ (by norm_num)
  apply Finset.sum_pos'
  · intro a _
    apply Finset.sum_nonneg
    intro b _
    exact Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hZero a b) (hZero a c))
      (hTerm a b c).le
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro b _
      exact Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hZero 0 b) (hZero 0 c))
        (hTerm 0 b c).le
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro c _
        exact mul_nonneg (mul_nonneg (hZero 0 0) (hZero 0 c)) (hTerm 0 0 c).le
      · exact ⟨0, Finset.mem_univ _, by simpa [jc] using hTerm 0 0 0⟩

private noncomputable def bilinear (T : Topology) (u v : Weights) : ℝ :=
  ∑ i, ∑ j, u i * gram T i j * v j

private theorem gram_comm (T : Topology) (i j : Coord) : gram T i j = gram T j i := by
  unfold gram
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem bilinear_comm (T : Topology) (u v : Weights) :
    bilinear T u v = bilinear T v u := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [gram_comm T j i]
  ring

private theorem bilinear_add_left (T : Topology) (u v w : Weights) :
    bilinear T (fun i => u i + v i) w = bilinear T u w + bilinear T v w := by
  simp only [bilinear, add_mul, Finset.sum_add_distrib]

private theorem bilinear_add_right (T : Topology) (u v w : Weights) :
    bilinear T u (fun j => v j + w j) = bilinear T u v + bilinear T u w := by
  simp only [bilinear, mul_add, Finset.sum_add_distrib]

theorem gram_quadratic_form (T : Topology) (u : Weights) :
    (∑ i, ∑ j, u i * gram T i j * u j) =
      ∑ y, (∑ i, u i * jacobian T i y)^2 / star y := by
  let f (i j : Coord) (y : Pattern) :=
    u i * jacobian T i y * (u j * jacobian T j y) / star y
  calc
    (∑ i, ∑ j, u i * gram T i j * u j) = ∑ i, ∑ j, ∑ y, f i j y := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [gram, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by dsimp [f]; ring
    _ = ∑ i, ∑ y, ∑ j, f i j y :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ y, ∑ i, ∑ j, f i j y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [f, pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_comm

theorem constrained_optimality (T : Topology) (h : Weights)
    (h₅ : 0 ≤ h 5) (h₆ : 0 ≤ h 6)
    (hKKT : ∀ i : Coord,
      let g := normal T i - ∑ j, gram T i j * h j
      if i = 5 ∨ i = 6 then g ≤ 0 ∧ g * h i = 0 else g = 0) :
    coefficient T = (∑ i, normal T i * h i) - (∑ i, ∑ j, h i * gram T i j * h j) / 2 := by
  classical
  let objective (v : Weights) := (∑ i, normal T i * v i) - bilinear T v v / 2
  let feasible := {r : ℝ | ∃ v : Weights, 0 ≤ v 5 ∧ 0 ≤ v 6 ∧ r = objective v}
  have hBound (v : Weights) (hv₅ : 0 ≤ v 5) (hv₆ : 0 ≤ v 6) : objective v ≤ objective h := by
    let d (i : Coord) := v i - h i
    have hv : v = fun i => h i + d i := by
      funext i
      dsimp [d]
      ring
    have hQuad : 0 ≤ bilinear T d d := by
      unfold bilinear
      rw [gram_quadratic_form]
      exact Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (star_positive y).le
    have hLinear : (∑ i, d i * (normal T i - ∑ j, gram T i j * h j)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      let g := normal T i - ∑ j, gram T i j * h j
      have hi := hKKT i
      change (if i = 5 ∨ i = 6 then g ≤ 0 ∧ g * h i = 0 else g = 0) at hi
      change (v i-h i)*g ≤ 0
      by_cases hConstrained : i = 5 ∨ i = 6
      · rw [ite_eq_left hConstrained] at hi
        have hV : 0 ≤ v i := by rcases hConstrained with rfl | rfl <;> assumption
        rw [sub_mul, mul_comm (h i), hi.2, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hV hi.1
      · rw [ite_eq_right hConstrained] at hi
        rw [hi, mul_zero]
    have hRewrite : (∑ i, d i * (normal T i - ∑ j, gram T i j * h j)) =
        (∑ i, normal T i * d i) - bilinear T d h := by
      unfold bilinear
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_sub, Finset.mul_sum, ← mul_assoc]
      rw [mul_comm (normal T i)]
    have hNormal : (∑ i, normal T i * v i) =
        (∑ i, normal T i * h i) + ∑ i, normal T i * d i := by
      conv_lhs => rw [hv]
      simp only [mul_add, Finset.sum_add_distrib]
    have hBilinear : bilinear T v v = bilinear T h h + 2*bilinear T d h + bilinear T d d := by
      conv_lhs => rw [hv]
      rw [bilinear_add_left, bilinear_add_right, bilinear_add_right, bilinear_comm T h d]
      ring
    unfold objective
    rw [hNormal, hBilinear]
    rw [hRewrite] at hLinear
    linarith only [hLinear, hQuad]
  have hMem : objective h ∈ feasible := ⟨h, h₅, h₆, rfl⟩
  have hUpper : ∀ r ∈ feasible, r ≤ objective h := by
    rintro r ⟨v, hv₅, hv₆, rfl⟩
    exact hBound v hv₅ hv₆
  exact le_antisymm (csSup_le ⟨_, hMem⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hMem)

theorem peaks_not_one_tbr : ¬ tbrCompatible peakA peakB := by
  unfold tbrCompatible
  decide

theorem tbr_compatible_symm {T U : Topology} (h : tbrCompatible T U) :
    tbrCompatible U T := by
  rcases h with h | ⟨C, hT, hU⟩ | ⟨i, hi⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨C, hU, hT⟩)
  · exact Or.inr (Or.inr ⟨i, hi.symm⟩)

theorem tabulated_gap (T : Topology) (hT : T ≠ peakA) (hU : T ≠ peakB) :
    tabulatedCoefficient T < 3606 ∧
      3724 < min (tabulatedCoefficient peakA) (tabulatedCoefficient peakB) := by
  constructor
  · cases T <;> norm_num [peakA, peakB, tabulatedCoefficient] at *
  · exact lt_min (by norm_num [peakA, tabulatedCoefficient])
      (by norm_num [peakB, tabulatedCoefficient])

theorem population_gap_of_uniform_error (L : Topology → ℝ) (base x K : ℝ)
    (hx : 0 < x) (hSmall : 2*K*x^2 < 3724-3606)
    (hExpansion : ∀ T, |L T - base - x^4*tabulatedCoefficient T| ≤ K*x^6)
    (T : Topology) (hA : T ≠ peakA) (hB : T ≠ peakB) :
    L T < min (L peakA) (L peakB) := by
  obtain ⟨hT, hPeaks⟩ := tabulated_gap T hA hB
  have upper := (abs_le.mp (hExpansion T)).2
  have hScale := mul_lt_mul_of_pos_left hSmall (pow_pos hx 4)
  have hComp := mul_lt_mul_of_pos_left hT (pow_pos hx 4)
  have above (U : Topology) (hU : 3724 < tabulatedCoefficient U) : L T < L U := by
    have lower := (abs_le.mp (hExpansion U)).1
    have hPeak := mul_lt_mul_of_pos_left hU (pow_pos hx 4)
    nlinarith only [upper, lower, hComp, hPeak, hScale]
  exact lt_min (above peakA (hPeaks.trans_le (min_le_left _ _)))
    (above peakB (hPeaks.trans_le (min_le_right _ _)))

theorem empirical_score_bounds (D Dhat Q : Law) (eta : ℝ)
    (_hEta : 0 ≤ eta ∧ eta < 1)
    (_hD : ∀ y, 0 < D y)
    (hRel : ∀ y, (1 - eta) * D y ≤ Dhat y ∧ Dhat y ≤ (1 + eta) * D y)
    (hQ : ∀ y, 0 < Q y ∧ Q y ≤ 1) :
    (1 + eta) * score D Q ≤ score Dhat Q ∧ score Dhat Q ≤ (1 - eta) * score D Q := by
  simp only [score, Finset.mul_sum, ← mul_assoc]
  exact ⟨Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonpos_right (hRel y).2 (Real.log_nonpos (hQ y).1.le (hQ y).2),
    Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonpos_right (hRel y).1 (Real.log_nonpos (hQ y).1.le (hQ y).2)⟩

theorem step_power_kernel (K : Kernel) (hK : isKernel K) (n : ℕ) :
    isKernel (stepPower K n) := by
  classical
  induction n with
  | zero =>
    constructor
    · intro T U
      by_cases h : T = U <;> simp [stepPower, h]
    · intro T
      simp [stepPower]
  | succ n h =>
    constructor
    · intro T U
      rw [stepPower]
      exact Finset.sum_nonneg fun V _ => mul_nonneg (h.1 T V) (hK.1 V U)
    · intro T
      simp only [stepPower]
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, hK.2, mul_one] using h.2 T

private theorem remaining_complement (pi : TopologyLaw) (hPi : ∑ V, pi V = 1)
    (T U : Topology) (hTU : T ≠ U) (hPair : pi T + pi U = pi peakA + pi peakB) :
    (∑ V ∈ (Finset.univ.erase T).erase U, pi V) = remaining pi := by
  classical
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset Topology) pi (Finset.mem_univ T)
  have h₂ := Finset.sum_erase_add ((Finset.univ : Finset Topology).erase T) pi
    (Finset.mem_erase.mpr ⟨Ne.symm hTU, Finset.mem_univ U⟩)
  unfold remaining
  linarith only [h₁, h₂, hPi, hPair]

private theorem singleton_tv (p q : TopologyLaw) (hp : ∑ V, p V = 1)
    (hq : ∑ V, q V = 1) (T : Topology) :
    p T - q T ≤ totalVariation p q := by
  classical
  have hpSum := Finset.sum_erase_add (Finset.univ : Finset Topology) p (Finset.mem_univ T)
  have hqSum := Finset.sum_erase_add (Finset.univ : Finset Topology) q (Finset.mem_univ T)
  have hAbs := Finset.sum_erase_add (Finset.univ : Finset Topology) (fun V => |p V-q V|)
    (Finset.mem_univ T)
  have hBound : (∑ V ∈ (Finset.univ : Finset Topology).erase T, (q V-p V)) ≤
      ∑ V ∈ (Finset.univ : Finset Topology).erase T, |p V-q V| :=
    Finset.sum_le_sum fun V _ => by simpa only [neg_sub] using neg_le_abs (p V-q V)
  simp only [Finset.sum_sub_distrib] at hBound
  unfold totalVariation
  linarith only [hp, hq, hpSum, hqSum, hAbs, hBound, le_abs_self (p T-q T)]

theorem stationary_escape (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (T : Topology) (hPeak : T = peakA ∨ T = peakB) (hPos : 0 < pi T) (t : ℕ) :
    1 - pi T - (t : ℝ) * remaining pi / pi T ≤ totalVariation (stepPower K t T) pi := by
  classical
  obtain ⟨U, hTU, hPair, hImpossible⟩ :
      ∃ U, T ≠ U ∧ pi T + pi U = pi peakA + pi peakB ∧ ¬ tbrCompatible T U := by
    rcases hPeak with rfl | rfl
    · exact ⟨peakB, by decide, rfl, peaks_not_one_tbr⟩
    · exact ⟨peakA, by decide, add_comm .., fun h => peaks_not_one_tbr (tbr_compatible_symm h)⟩
  have hZero : K T U = 0 := le_antisymm
    (le_of_not_gt fun h => hImpossible (hMoves T U h)) (hK.1 T U)
  let rest := (Finset.univ.erase T).erase U
  have hFlow (V : Topology) : pi T * K T V ≤ pi V := by
    rw [← hPi.2.2 V]
    exact Finset.single_le_sum (fun W _ => mul_nonneg (hPi.1 W) (hK.1 W V)) (Finset.mem_univ T)
  have hR : (∑ V ∈ rest, pi V) = remaining pi :=
    remaining_complement pi hPi.2.1 T U hTU hPair
  have hExitSum : (∑ V ∈ rest, K T V) = 1 - K T T := by
    have h₁ := Finset.sum_erase_add (Finset.univ : Finset Topology) (K T) (Finset.mem_univ T)
    have h₂ := Finset.sum_erase_add ((Finset.univ : Finset Topology).erase T) (K T)
      (Finset.mem_erase.mpr ⟨Ne.symm hTU, Finset.mem_univ U⟩)
    change (∑ V ∈ (Finset.univ.erase T).erase U, K T V) = _
    linarith only [h₁, h₂, hZero, hK.2 T]
  have hExit : 1 - K T T ≤ remaining pi / pi T := by
    apply (le_div_iff₀ hPos).2
    rw [← hExitSum, ← hR, Finset.sum_mul]
    exact Finset.sum_le_sum fun V _ => by simpa only [mul_comm] using hFlow V
  have hExitNonneg : 0 ≤ 1 - K T T := by
    rw [← hExitSum]
    exact Finset.sum_nonneg fun V _ => hK.1 T V
  have hStay (n : ℕ) : 1 - (n : ℝ) * (remaining pi / pi T) ≤ stepPower K n T T := by
    induction n with
    | zero => simp [stepPower]
    | succ n hn =>
      have hPower := step_power_kernel K hK n
      have hLeOne : stepPower K n T T ≤ 1 := by
        rw [← hPower.2 T]
        exact Finset.single_le_sum (fun V _ => hPower.1 T V) (Finset.mem_univ T)
      have hSingle : stepPower K n T T * K T T ≤ stepPower K (n+1) T T := by
        rw [stepPower]
        exact Finset.single_le_sum (fun V _ => mul_nonneg (hPower.1 T V) (hK.1 V T))
          (Finset.mem_univ T)
      have hLoss := mul_le_mul_of_nonneg_right hLeOne hExitNonneg
      push_cast
      nlinarith only [hn, hLoss, hExit, hSingle]
  have hTV := singleton_tv (stepPower K t T) pi (step_power_kernel K hK t |>.2 T) hPi.2.1 T
  rw [mul_div_assoc]
  linarith only [hStay t, hTV]

theorem finite_mixing_barrier (K : Kernel) (pi : TopologyLaw) (hK : isKernel K)
    (hPi : isStationary K pi) (hMoves : ∀ T U, 0 < K T U → tbrCompatible T U)
    (hPeaks : 0 < min (pi peakA) (pi peakB)) (N t : ℕ) (c : ℝ) (_hc : 0 < c)
    (hRatio : remaining pi / min (pi peakA) (pi peakB) ≤ Real.exp (-c * N))
    (hTime : 4 * (t : ℝ) < Real.exp (c * N)) :
    ∃ T, 1 / 4 < totalVariation (stepPower K t T) pi := by
  have hR := remaining_complement pi hPi.2.1 peakA peakB (by decide) rfl
  have hNonneg : 0 ≤ remaining pi := hR ▸ Finset.sum_nonneg (fun V _ => hPi.1 V)
  have hSmall : min (pi peakA) (pi peakB) ≤ 1/2 := by
    unfold remaining at hNonneg
    linarith [min_le_left (pi peakA) (pi peakB), min_le_right (pi peakA) (pi peakB)]
  obtain ⟨T, hPeak, hT⟩ : ∃ T, (T = peakA ∨ T = peakB) ∧
      pi T = min (pi peakA) (pi peakB) := by
    rcases le_total (pi peakA) (pi peakB) with h | h
    · exact ⟨peakA, Or.inl rfl, (min_eq_left h).symm⟩
    · exact ⟨peakB, Or.inr rfl, (min_eq_right h).symm⟩
  have hEscape := stationary_escape K pi hK hPi hMoves T hPeak (hT ▸ hPeaks) t
  rw [mul_div_assoc, hT] at hEscape
  have hScale := mul_le_mul_of_nonneg_left hRatio (Nat.cast_nonneg t)
  have hExp : (t : ℝ) * Real.exp (-c * N) < 1/4 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    linarith
  exact ⟨T, by linarith only [hSmall, hEscape, hScale, hExp]⟩

end JcSprTbr
