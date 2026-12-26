module

public import QuartetExponent.Defs

@[expose] public section

open scoped BigOperators

noncomputable section

namespace QuartetExponent

private theorem probEntry_le_one (p : State → ℝ) (pnonneg : ∀ i, 0 ≤ p i)
    (psum : ∑ i, p i = 1) (i : State) : p i ≤ 1 := by
  rw [← psum]
  exact Finset.single_le_sum (fun j _ => pnonneg j) (Finset.mem_univ i)

/-- The squared Euclidean distance of two state distributions is at most two. -/
theorem squared_distribution_gap (p q : State → ℝ)
    (pnonneg : ∀ i, 0 ≤ p i) (qnonneg : ∀ i, 0 ≤ q i)
    (psum : ∑ i, p i = 1) (qsum : ∑ i, q i = 1) :
    (∑ i, (p i - q i)^2) ≤ 2 := by
  calc
    _ ≤ ∑ i, (p i + q i) := by
      apply Finset.sum_le_sum
      intro i _
      have hp := probEntry_le_one p pnonneg psum i
      have hq := probEntry_le_one q qnonneg qsum i
      nlinarith only [mul_nonneg (pnonneg i) (sub_nonneg.mpr hp),
        mul_nonneg (qnonneg i) (sub_nonneg.mpr hq), mul_nonneg (pnonneg i) (qnonneg i)]
    _ = 2 := by rw [Finset.sum_add_distrib, psum, qsum]; norm_num

/-- A shared uniform component bounds the divergence of one conditional site law. -/
theorem uniform_mixture_kl_cap (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (μ ν : State → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i)
    (sμ : ∑ i, μ i = 1) (sν : ∑ i, ν i = 1) :
    (∑ i, ((1 - θ)/4 + θ * μ i) *
        Real.log (((1 - θ)/4 + θ * μ i) / ((1 - θ)/4 + θ * ν i))) ≤
      8 * θ^2 / (1 - θ) := by
  let floor := (1 - θ) / 4
  let p : State → ℝ := fun i => floor + θ * μ i
  let q : State → ℝ := fun i => floor + θ * ν i
  change (∑ i, p i * Real.log (p i / q i)) ≤ _
  have hf : 0 < floor := by dsimp [floor]; positivity
  have ppos (i : State) : 0 < p i := add_pos_of_pos_of_nonneg hf (mul_nonneg hθ (hμ i))
  have qfloor (i : State) : floor ≤ q i := by linarith [mul_nonneg hθ (hν i)]
  have qpos (i : State) : 0 < q i := hf.trans_le (qfloor i)
  have sum_p : ∑ i, p i = 1 := by
    simp [p, Finset.sum_add_distrib, ← Finset.mul_sum, sμ]
    dsimp [floor]
    ring
  have sum_q : ∑ i, q i = 1 := by
    simp [q, Finset.sum_add_distrib, ← Finset.mul_sum, sν]
    dsimp [floor]
    ring
  have each (i : State) :
      p i * Real.log (p i / q i) ≤ (θ^2 / floor) * (μ i - ν i)^2 + (p i - q i) := by
    have hdiff : p i - q i = θ * (μ i - ν i) := by dsimp [p, q]; ring
    calc
      _ ≤ p i * (p i / q i - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (ppos i) (qpos i))) (ppos i).le
      _ = (p i - q i)^2 / q i + (p i - q i) := by field_simp [(qpos i).ne']; ring
      _ ≤ (p i - q i)^2 / floor + (p i - q i) :=
        add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hf (qfloor i)) le_rfl
      _ = _ := by rw [hdiff]; ring
  calc
    _ ≤ ∑ i, ((θ^2 / floor) * (μ i - ν i)^2 + (p i - q i)) :=
      Finset.sum_le_sum (fun i _ => each i)
    _ ≤ (θ^2 / floor) * 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_p, sum_q,
        sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (squared_distribution_gap μ ν hμ hν sμ sν) (by positivity)
    _ = _ := by dsimp [floor]; field_simp; ring

/-- A mismatch error inside the manuscript's band gives a finite corrected distance. -/
theorem corrected_distance_band (d f observed : ℝ)
    (h : |observed - trueMismatch d| ≤
      (3 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * d) * (1 - Real.exp (-(4 / 9 : ℝ) * f))) :
    0 < 1 - (4 / 3 : ℝ) * observed ∧
      |-(3 / 4 : ℝ) * Real.log (1 - (4 / 3 : ℝ) * observed) - d| ≤ f / 3 := by
  let v := Real.exp (-(4 / 3 : ℝ) * d)
  let t := (4 / 9 : ℝ) * f
  let q := 1 - (4 / 3 : ℝ) * observed
  have hv : 0 < v := Real.exp_pos _
  have hlo : v * Real.exp (-t) ≤ q := by
    have h' := (abs_le.mp h).2
    unfold trueMismatch at h'
    rw [show (-(4 / 9 : ℝ)) * f = -t by dsimp [t]; ring] at h'
    change observed - (3 / 4 : ℝ) * (1 - v) ≤ (3 / 4 : ℝ) * v * (1 - Real.exp (-t)) at h'
    dsimp [q]
    linarith only [h']
  have hhi : q ≤ v * Real.exp t := by
    have h' := (abs_le.mp h).1
    unfold trueMismatch at h'
    rw [show (-(4 / 9 : ℝ)) * f = -t by dsimp [t]; ring] at h'
    change -((3 / 4 : ℝ) * v * (1 - Real.exp (-t))) ≤
      observed - (3 / 4 : ℝ) * (1 - v) at h'
    have hexp : 2 - Real.exp (-t) ≤ Real.exp t := by
      linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    calc
      q ≤ v * (2 - Real.exp (-t)) := by dsimp [q]; linarith only [h']
      _ ≤ v * Real.exp t := mul_le_mul_of_nonneg_left hexp hv.le
  have hq : 0 < q := (mul_pos hv (Real.exp_pos _)).trans_le hlo
  refine ⟨hq, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlog := Real.log_le_log hq hhi
    rw [Real.log_mul hv.ne' (Real.exp_pos t).ne', Real.log_exp] at hlog
    change -(3 / 4 : ℝ) * Real.log q - d ≥ -(f / 3)
    dsimp [v, t] at hlog
    rw [Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log (mul_pos hv (Real.exp_pos (-t))) hlo
    rw [Real.log_mul hv.ne' (Real.exp_pos (-t)).ne', Real.log_exp] at hlog
    change -(3 / 4 : ℝ) * Real.log q - d ≤ f / 3
    dsimp [v, t] at hlog
    rw [Real.log_exp] at hlog
    linarith

/-- A strict quartet margin remains strict under the six distance error bounds. -/
theorem four_point_margin (d estimated : Fin 4 → Fin 4 → ℝ) (f : ℝ) (hf : 0 < f)
    (target : Split)
    (gap : ∀ alternative, alternative ≠ target → 2 * f ≤ pairSums d alternative - pairSums d target)
    (error : ∀ i j, i < j → |estimated i j - d i j| ≤ f / 3) :
    ∀ alternative, alternative ≠ target → pairSums estimated target < pairSums estimated alternative := by
  have twice (a b c e : ℝ) (ha : |a - b| ≤ f / 3) (hc : |c - e| ≤ f / 3) :
      |(a + c) - (b + e)| ≤ 2 * f / 3 := by
    rw [show (a + c) - (b + e) = (a - b) + (c - e) by ring]
    exact (abs_add_le (a - b) (c - e)).trans ((add_le_add ha hc).trans_eq (by ring))
  have hp (i : Split) : |pairSums estimated i - pairSums d i| ≤ 2 * f / 3 := by
    fin_cases i <;> norm_num [pairSums] <;> apply twice <;> apply error <;> decide
  intro alternative different
  have htarget := (abs_le.mp (hp target)).2
  have halt := (abs_le.mp (hp alternative)).1
  linarith [gap alternative different]

/-- Projection coordinates of a near-diameter pair belong to the endpoint neighborhoods. -/
theorem endpoint_projection_bounds (D surplus deficit first last length : ℕ)
    (ordered : first ≤ last) (onPath : last ≤ D)
    (near : D + surplus ≤ length + deficit)
    (depth : length ≤ (last - first) + 2 + 2 * surplus)
    (fewSurplus : surplus ≤ deficit) :
    first ≤ 2 * deficit + 2 ∧ D - last ≤ 2 * deficit + 2 := by
  omega

/-- Unordered pairs that meet both endpoint sets inject into their Cartesian product. -/
theorem endpoint_pair_cap {L : Type*} [LinearOrder L]
    (pairs : Finset (L × L)) (left right : Finset L) (j : ℕ)
    (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (cover : ∀ p ∈ pairs, (p.1 ∈ left ∧ p.2 ∈ right) ∨ (p.2 ∈ left ∧ p.1 ∈ right))
    (leftSize : left.card ≤ 3 * (j + 1))
    (rightSize : right.card ≤ 3 * (j + 1)) :
    pairs.card ≤ 9 * (j + 1)^2 := by
  let orient (p : L × L) := if p.1 ∈ left ∧ p.2 ∈ right then p else p.swap
  have hcard : pairs.card ≤ (left.product right).card := by
    apply Finset.card_le_card_of_injOn orient
    · intro p hp
      rcases cover p hp with h | h
      · simp [orient, h]
      · by_cases h' : p.1 ∈ left ∧ p.2 ∈ right
        · simp [orient, h']
        · simpa [orient, h'] using h
    · intro p hp q hq same
      have hltp := ordered p hp
      have hltq := ordered q hq
      dsimp [orient] at same
      split at same <;> split at same
      · exact same
      · have hpq := congrArg Prod.fst same
        have hqp := congrArg Prod.snd same
        simp at hpq hqp
        exact False.elim (lt_asymm hltp (by simpa [hpq, hqp] using hltq))
      · have hpq := congrArg Prod.fst same
        have hqp := congrArg Prod.snd same
        simp at hpq hqp
        exact False.elim (lt_asymm hltq (by simpa [hpq, hqp] using hltp))
      · exact Prod.swap_injective same
  change pairs.card ≤ (left ×ˢ right).card at hcard
  rw [Finset.card_product] at hcard
  exact hcard.trans ((Nat.mul_le_mul leftSize rightSize).trans_eq (by ring))

/-- A testing information inequality and a one-site KL cap give the explicit lower bound. -/
theorem sample_lower_from_information (n : ℕ) (hn : 5 ≤ n)
    (g delta divergence : ℝ) (hg : 0 < g) (k : ℕ)
    (cap : divergence ≤ 8 * (theta n g)^2 / (1 - theta n g))
    (test : (1 - 2 * delta) * Real.log ((1 - delta) / delta) ≤ (k : ℝ) * divergence) :
    lowerSites n g delta ≤ (k : ℝ) := by
  have hpos : 0 < theta n g := Real.exp_pos _
  have hlt : theta n g < 1 := by
    unfold theta
    apply Real.exp_lt_one_iff.mpr
    have hs : (0 : ℝ) < (n - 4 : ℕ) := by exact_mod_cast (show 0 < n - 4 by omega)
    have hgn := mul_pos hg hs
    nlinarith
  have hcoef : 0 ≤ (1 - theta n g) / (8 * (theta n g)^2) := by
    exact div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
  have hdata := test.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k))
  have hbound := mul_le_mul_of_nonneg_left hdata hcoef
  have hcancel :
      (1 - theta n g) / (8 * (theta n g)^2) *
        ((k : ℝ) * (8 * (theta n g)^2 / (1 - theta n g))) = (k : ℝ) := by
    field_simp [hpos.ne', (sub_pos.mpr hlt).ne']
  rw [hcancel] at hbound
  exact hbound

/-- The auxiliary pair separates the two homogeneous caterpillar models. -/
theorem nearby_mismatch_gap_pos (g : ℝ) (hg : 0 < g) : 0 < nearbyGap g := by
  have hs : Real.exp (-(4 / 3 : ℝ) * (5 * g)) <
      Real.exp (-(4 / 3 : ℝ) * (3 * g)) := by
    apply Real.exp_lt_exp.mpr
    linarith
  unfold nearbyGap trueMismatch
  linarith

/-- The tail of the deficit-grouped error bound is dominated by a geometric term. -/
theorem deficit_exponential_bound (u beta : ℝ) (hu : 1 ≤ u) (hbeta : 0 ≤ beta) (j : ℕ) :
    Real.exp (-u * (1 + beta)^j) ≤ Real.exp (-u) * (Real.exp (-beta))^j := by
  have hb : 1 + beta * (j : ℝ) ≤ (1 + beta)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        _ ≤ (1 + beta * (j : ℝ)) * (1 + beta) := by
          nlinarith [mul_nonneg (sq_nonneg beta) (Nat.cast_nonneg (α := ℝ) j)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ u by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hbeta (Nat.cast_nonneg (α := ℝ) j))
  nlinarith only [h₁, h₂]


end QuartetExponent
