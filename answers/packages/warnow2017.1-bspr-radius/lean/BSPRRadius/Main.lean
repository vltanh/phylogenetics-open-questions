module

public import BSPRRadius.Defs

@[expose] public section

open scoped BigOperators

namespace BSPRRadius

noncomputable section

open Finset Filter Topology

private theorem geometric (n : ℕ) :
    ∑ j ∈ Icc 1 n, outsideIncrease j = primaryMass n := by
  induction n with
  | zero => simp [primaryMass]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    unfold primaryMass outsideIncrease
    rw [pow_succ, pow_succ]
    ring

private theorem moved (k : ℕ) : movedIncrease k = secondaryMass k := by
  let m := k / 2
  let n := (k + 1) / 2
  let s := (Icc 1 k).filter (fun i => k+1 < 2*i)
  have h₁ : ∑ i ∈ s, (1/2 : ℝ)^(k-i+2) = primaryMass m := by
    rw [← geometric]
    apply sum_bij (fun i _ => k-i+1)
    · simp only [s, m, mem_filter, mem_Icc]
      intros
      omega
    · simp only [s, mem_filter, mem_Icc]
      intros
      omega
    · intro j hj
      simp only [mem_Icc, m] at hj
      refine ⟨k-j+1, ?_, by omega⟩
      simp only [s, mem_filter, mem_Icc]
      omega
    · intro i _
      rfl
  have h₂ : ∑ i ∈ s, (1/2 : ℝ)^(i+1) = (1/2 : ℝ)^n * primaryMass m := by
    rw [← geometric, mul_sum]
    apply sum_bij (fun i _ => i-n)
    · simp only [s, m, n, mem_filter, mem_Icc]
      intros
      omega
    · simp only [s, n, mem_filter, mem_Icc]
      intros
      omega
    · intro j hj
      refine ⟨j+n, ?_, ?_⟩ <;> simp only [s, n, mem_filter, mem_Icc] <;>
        simp only [mem_Icc, m] at hj <;> omega
    · intro i hi
      simp only [s, mem_filter, mem_Icc] at hi
      rw [outsideIncrease, ← pow_add, show n+(i-n+1) = i+1 by unfold n; omega]
  unfold movedIncrease
  rw [← sum_filter, sum_sub_distrib, h₁, h₂]
  unfold primaryMass secondaryMass m n
  ring

private theorem basic (k : ℕ) (hk : 1 ≤ k) :
    0 < primaryMass k ∧ 0 ≤ secondaryMass k ∧ secondaryMass k < primaryMass k := by
  have aux (j : ℕ) : (1 / 2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have pos (j : ℕ) : 0 < (1 / 2 : ℝ)^j := by positivity
  have lt (j : ℕ) (hj : j ≠ 0) : (1 / 2 : ℝ)^j < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hj
  unfold primaryMass secondaryMass
  refine ⟨by linarith [lt k (by omega)], div_nonneg
    (mul_nonneg (sub_nonneg.mpr (aux _)) (sub_nonneg.mpr (aux _))) (by norm_num), ?_⟩
  have c : (1/2 : ℝ)^k = (1/2 : ℝ)^(k/2) * (1/2 : ℝ)^((k+1)/2) := by
    rw [← pow_add, show k/2+(k+1)/2=k by omega]
  rw [c]
  nlinarith only [mul_pos (pos (k/2)) (sub_pos.mpr (lt ((k+1)/2) (by omega))),
    mul_nonneg (sub_nonneg.mpr (aux (k/2))) (pos ((k+1)/2)).le]

private theorem mass_ratio (k l : ℕ) (h : k ≤ l) :
    primaryMass l * secondaryMass k ≤ primaryMass k * secondaryMass l := by
  have aux (i j : ℕ) (hij : i ≤ j) : (1/2 : ℝ)^j ≤ (1/2 : ℝ)^i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have fact (m : ℕ) : (1/2 : ℝ)^m =
      (1/2 : ℝ)^(m/2) * (1/2 : ℝ)^((m+1)/2) := by
    rw [← pow_add, show m/2+(m+1)/2=m by omega]
  have alg (x y u v : ℝ) (hu : u ≤ x) (hv : v ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
      (1-u*v)/2 * ((1-x)*(1-y)/2) ≤ (1-x*y)/2 * ((1-u)*(1-v)/2) := by
    have iden : (1-x*y)*(1-u)*(1-v) - (1-u*v)*(1-x)*(1-y) =
        (x-u)*(1-v)*(1-y) + (y-v)*(1-u)*(1-x) := by ring
    have hx : 0 ≤ (x-u)*(1-v)*(1-y) := mul_nonneg (mul_nonneg
      (sub_nonneg.mpr hu) (sub_nonneg.mpr (hv.trans hy1))) (sub_nonneg.mpr hy1)
    have hy : 0 ≤ (y-v)*(1-u)*(1-x) := mul_nonneg (mul_nonneg
      (sub_nonneg.mpr hv) (sub_nonneg.mpr (hu.trans hx1))) (sub_nonneg.mpr hx1)
    linarith
  unfold primaryMass secondaryMass
  rw [fact k, fact l]
  apply alg
  · apply aux; omega
  · apply aux; omega
  all_goals exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem disturbance {P : Type*} [Fintype P] (δ truth observed : P → ℝ) (ε : ℝ)
    (error : ∀ p, |observed p - truth p| ≤ ε) :
    scoreGain δ truth - ε * lOne δ ≤ scoreGain δ observed := by
  unfold scoreGain lOne
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := mul_le_mul_of_nonneg_left (error p) (abs_nonneg (δ p))
  have t := neg_le_abs (δ p * (observed p - truth p))
  rw [abs_mul] at t
  linarith

/-- Lemma 2. The two geometric sums in the positive-mass calculation. -/
theorem path_positive_mass (k : ℕ) (_hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, outsideIncrease j) = primaryMass k ∧
    movedIncrease k = secondaryMass k := by
  exact ⟨geometric k, moved k⟩

/-- Lemma 3. Outside-pair triangle slack gives the true-score gain after
canceling pendant shifts and splitting by ports. -/
theorem stem_gain (k : ℕ) (hk : 1 ≤ k) (w : ℝ) (s d₀ : ℕ → ℝ)
    (slack : ∀ j ∈ Finset.Icc 1 k, 2 * w ≤ s 0 + s j - d₀ j) :
    2 * w * primaryMass k ≤
      ∑ j ∈ Finset.Icc 1 k, outsideIncrease j * (s 0 + s j - d₀ j) := by
  rw [← (path_positive_mass k hk).1, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (slack j hj) (by unfold outsideIncrease; positivity)

/-- Inequality (1) and its strict one-move threshold. -/
theorem one_move_radius {Pair : Type*} [Fintype Pair]
    (k : ℕ) (hk : 1 ≤ k) (w ε : ℝ) (_hw : 0 < w)
    (δ truth observed : Pair → ℝ)
    (mass : lOne δ = 2 * (2 * primaryMass k + secondaryMass k))
    (gain : 2 * w * primaryMass k ≤ scoreGain δ truth)
    (error : ∀ p, |observed p - truth p| ≤ ε) :
    2 * w * primaryMass k - 2 * ε * (2 * primaryMass k + secondaryMass k)
        ≤ scoreGain δ observed ∧
      (ε < w * radius k → 0 < scoreGain δ observed) := by
  have h := disturbance δ truth observed ε error
  rw [mass] at h
  have bound := le_trans (sub_le_sub gain (le_refl _)) h
  rw [← mul_assoc ε, mul_comm ε] at bound
  refine ⟨bound, fun he => lt_of_lt_of_le ?_ bound⟩
  obtain ⟨hp, hs, _⟩ := basic k hk
  rw [radius, ← mul_div_assoc] at he
  have hh := (lt_div_iff₀ (by positivity : 0 < 2 * primaryMass k + secondaryMass k)).mp he
  linarith

/-- Scalar inequalities in Theorem 1. -/
theorem radius_bounds (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l) :
    1 / 3 < radius l ∧ radius l ≤ radius k ∧ radius k ≤ 1 / 2 := by
  obtain ⟨pk, gk, _⟩ := basic k hk
  obtain ⟨pl, gl, hl⟩ := basic l (by omega)
  have dk : 0 < 2 * primaryMass k + secondaryMass k := by positivity
  have dl : 0 < 2 * primaryMass l + secondaryMass l := by positivity
  unfold radius
  rw [lt_div_iff₀ dl, div_le_div_iff₀ dl dk, div_le_iff₀ dk]
  exact ⟨by linarith, by linarith [mass_ratio k l hkl], by linarith⟩

/-- Theorem 1, finite search reduction. The move hypothesis is supplied by
the common-cherry graph step and Lemmas 2 and 3. -/
theorem global_finite_radius {Tree : Type*} [Fintype Tree]
    (n : ℕ) (_hn : 4 ≤ n) (f ε : ℝ) (hf : 0 < f)
    (truth : Tree) (spr : Tree → Tree → Prop) (score : Tree → ℝ)
    (moves : ∀ t, t ≠ truth → ∃ u k w,
      spr t u ∧ 1 ≤ k ∧ k ≤ n - 3 ∧ f ≤ w ∧
      (ε < w * radius k → score u < score t))
    (error : ε < f * radius (n - 3)) :
    ∀ t, LocallyOptimal spr score t ↔ t = truth := by
  have onlyTruth (t : Tree) (ht : LocallyOptimal spr score t) : t = truth := by
    by_contra ne
    obtain ⟨u,k,w,hu,hk,kn,fw,better⟩ := moves t ne
    obtain ⟨h₁,h₂,_⟩ := radius_bounds k (n-3) hk kn
    have h₃ : f * radius (n-3) ≤ w * radius k :=
      mul_le_mul fw h₂ (by linarith) (hf.le.trans fw)
    exact (not_lt.mpr (ht _ hu)) (better (error.trans_le h₃))
  obtain ⟨m, _, least⟩ := exists_min_image univ score ⟨truth, mem_univ truth⟩
  have opt : LocallyOptimal spr score m := fun u _ => least u (mem_univ u)
  exact fun t => ⟨onlyTruth t, fun eq => (eq.trans (onlyTruth m opt).symm).symm ▸ opt⟩

/-- Proposition 4. A perturbation along the signs of the signed masses
attains the norm penalty. The true metric realizing equality is in the paper. -/
theorem sharp_disturbance {Pair : Type*} [Fintype Pair]
    (δ truth : Pair → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ observed : Pair → ℝ, (∀ p, |observed p - truth p| ≤ ε) ∧
      scoreGain δ observed = scoreGain δ truth - ε * lOne δ := by
  let obs := fun p => if 0 ≤ δ p then truth p - ε else truth p + ε
  refine ⟨obs, fun p => ?_, ?_⟩
  · unfold obs
    split <;> rw [abs_le] <;> constructor <;> linarith
  · unfold scoreGain lOne
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold obs
    split
    · rename_i h
      rw [abs_of_nonneg h]
      ring
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring

/-- Lemma 5. The geometry provides an internal cut expansion after
pendant terms have canceled. The exact verifier supplies these hypotheses
for one neighbor per wrong tree through eight taxa. -/
theorem robust_neighbor {Pair Edge : Type*} [Fintype Pair] [Fintype Edge]
    (δ truth observed : Pair → ℝ) (cutMass length : Edge → ℝ) (f ε : ℝ)
    (hf : 0 < f) (edgeExpansion : scoreGain δ truth = ∑ e, length e * cutMass e)
    (shortest : ∀ e, f ≤ length e) (cutNonneg : ∀ e, 0 ≤ cutMass e)
    (margin : lOne δ ≤ 2 * ∑ e, cutMass e) (massPos : 0 < lOne δ)
    (errors : ∀ p, |observed p - truth p| ≤ ε) (error : ε < f / 2) :
    0 < scoreGain δ observed := by
  have bd : f * (∑ e, cutMass e) ≤ scoreGain δ truth := by
    rw [edgeExpansion, mul_sum]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (shortest e) (cutNonneg e)
  apply lt_of_lt_of_le _ (disturbance δ truth observed ε errors)
  linarith only [bd, mul_le_mul_of_nonneg_left margin hf.le,
    mul_lt_mul_of_pos_right error massPos]

/-- The midpoint used in Theorem 6, applied to two distinct unit-edge trees. -/
theorem midpoint_upper_bound {Pair : Type*}
    (a b : Pair → ℝ) (difference : ∀ p, |a p - b p| ≤ 1) :
    ∀ p, |(a p + b p) / 2 - a p| ≤ 1 / 2 ∧
      |(a p + b p) / 2 - b p| ≤ 1 / 2 := by
  intro p
  obtain ⟨hl,hr⟩ := abs_le.mp (difference p)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Lemma 7. A common scalar shift disappears from the post-reduction error. -/
theorem convex_reduction_preserves_error (a b estA estB «λ» c ε : ℝ)
    (nonneg : 0 ≤ «λ») (atMostOne : «λ» ≤ 1)
    (errorA : |estA - a| ≤ ε) (errorB : |estB - b| ≤ ε) :
    |(«λ» * estA + (1 - «λ») * estB - c) -
      («λ» * a + (1 - «λ») * b - c)| ≤ ε := by
  obtain ⟨al,ar⟩ := abs_le.mp errorA
  obtain ⟨bl,br⟩ := abs_le.mp errorB
  have n : 0 ≤ 1 - «λ» := by linarith
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left al nonneg, mul_le_mul_of_nonneg_left bl n]
  · linarith only [mul_le_mul_of_nonneg_left ar nonneg, mul_le_mul_of_nonneg_left br n]

private theorem monoA {k l : ℕ} (h : k ≤ l) : primaryMass k ≤ primaryMass l := by
  unfold primaryMass
  linarith [pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h]

private theorem monoC {k l : ℕ} (h : k ≤ l) : cancellation l ≤ cancellation k := by
  unfold cancellation
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

private theorem posJoint (k : ℕ) (h : 4 ≤ k) :
    0 < 2 * primaryMass k + secondaryMass k - cancellation k := by
  have m := monoA h
  have c := monoC h
  norm_num [primaryMass, cancellation] at m c ⊢
  linarith [(basic k (by omega)).2.1]

/-- The combined threshold improves the directed-move bound. -/
theorem joint_bounds (k K : ℕ) (hk : 4 ≤ k) (hK : k ≤ K) :
    radius K < finiteRadius K ∧ finiteRadius K ≤ jointRadius k ∧ finiteRadius K ≤ radius 3 := by
  have hn : 4 ≤ K := hk.trans hK
  have a := basic K (by omega)
  have d : 0 < 2 * primaryMass K + secondaryMass K := by linarith [a.1, a.2.1]
  have small : radius K < radius 3 :=
    lt_of_le_of_lt (radius_bounds 4 K (by decide) hn).2.1 (by
      norm_num [radius, primaryMass, secondaryMass])
  refine ⟨lt_min small ?_, le_trans (min_le_right _ _) ?_, min_le_left _ _⟩
  · rw [radius, jointRadius, div_lt_div_iff₀ d (posJoint K hn)]
    have hc : 0 < cancellation K := by unfold cancellation; positivity
    linarith only [mul_pos a.1 hc]
  · rw [jointRadius, jointRadius, div_le_div_iff₀ (posJoint K hn) (posJoint k hk)]
    have c : 0 ≤ cancellation K := by unfold cancellation; positivity
    have t := mul_le_mul (monoA hK) (monoC hK) c a.1.le
    linarith only [t, mass_ratio k K hK]

/-- Interior coordinates where moving opposite members of a cherry has opposite signs. -/
theorem opposite_ports (k : ℕ) (hk : 4 ≤ k) :
    let i := (k+1)/2 + 1
    1 ≤ i ∧ i < k ∧
      (1/2 : ℝ)^(i+1) - (1/2 : ℝ)^(k-i+2) ≤ -cancellation k ∧
      (1/2 : ℝ)^(i+1) - (1/2 : ℝ)^(i+2) = cancellation k := by
  intro i
  have h : k-i+2 ≤ i := by unfold i; omega
  have c : cancellation k = (1/2 : ℝ)^(i+2) := rfl
  rw [c]
  refine ⟨by unfold i; omega, by unfold i; omega, ?_, ?_⟩
  · have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
    rw [pow_succ _ (i+1), pow_succ _ i]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) i]
  · rw [pow_succ _ (i+1)]
    ring

/-- Cancellation in the sum of the two signed coefficient vectors. -/
theorem paired_norm {P : Type*} [Fintype P] (a b : P → ℝ) (c : ℝ) (p q : P)
    (ne : p ≠ q) (ap : a p ≤ -c) (bp : b p = c)
    (aq : a q = c) (bq : b q ≤ -c) :
    lOne (fun i => a i + b i) ≤ lOne a + lOne b - 4*c := by
  classical
  let f := fun i => |a i| + |b i| - |a i + b i|
  have nn (i : P) : 0 ≤ f i := sub_nonneg.mpr (abs_add_le _ _)
  have near (x y : ℝ) (hx : x ≤ -c) (hy : y = c) : 2*c ≤ |x| + |y| - |x+y| := by
    rw [abs_of_nonpos (show x + y ≤ 0 by linarith)]
    linarith [neg_le_abs x, le_abs_self y]
  have hp : 2*c ≤ f p := near _ _ ap bp
  have hq : 2*c ≤ f q := by
    unfold f
    rw [add_comm (a q), add_comm |a q|]
    exact near _ _ bq aq
  have sm : ∑ i ∈ ({p,q} : Finset P), f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
  rw [sum_pair ne] at sm
  have eq : ∑ i, f i = lOne a + lOne b - lOne (fun i => a i + b i) := by
    unfold f lOne
    rw [sum_sub_distrib, sum_add_distrib]
  linarith

/-- A gain is positive in at least one of the two directions. -/
theorem joint_improvement {P : Type*} [Fintype P] (k : ℕ) (hk : 4 ≤ k)
    (w ε : ℝ) (a b truth observed : P → ℝ)
    (ma : lOne a = 2 * (2 * primaryMass k + secondaryMass k))
    (mb : lOne b = lOne a)
    (ga : 2 * w * primaryMass k ≤ scoreGain a truth)
    (gb : 2 * w * primaryMass k ≤ scoreGain b truth)
    (p q : P) (ne : p ≠ q)
    (ap : a p ≤ -cancellation k) (bp : b p = cancellation k)
    (aq : a q = cancellation k) (bq : b q ≤ -cancellation k)
    (error : ∀ i, |observed i - truth i| ≤ ε)
    (small : ε < w * jointRadius k) :
    0 < scoreGain a observed ∨ 0 < scoreGain b observed := by
  have norm := paired_norm a b _ p q ne ap bp aq bq
  rw [mb,ma] at norm
  have e := (abs_nonneg _).trans (error p)
  have d := disturbance (fun i => a i + b i) truth observed ε error
  have add (u : P → ℝ) : scoreGain (fun i => a i + b i) u =
      scoreGain a u + scoreGain b u := by simp only [scoreGain,add_mul,sum_add_distrib]
  rw [add,add] at d
  rw [jointRadius, ← mul_div_assoc, lt_div_iff₀ (posJoint k hk)] at small
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left norm e, small, ga, gb, d, h.1, h.2]

/-- Finite descent with either orientation available on longer paths. -/
theorem joint_finite_radius {Tree : Type*} [Fintype Tree]
    (K : ℕ) (hK : 4 ≤ K) (f ε : ℝ) (hf : 0 < f)
    (truth : Tree) (spr : Tree → Tree → Prop) (score : Tree → ℝ)
    (moves : ∀ t, t ≠ truth → ∃ k w, 1 ≤ k ∧ k ≤ K ∧ f ≤ w ∧
      (ε < w * (if k < 4 then radius k else jointRadius k) →
        ∃ u, spr t u ∧ score u < score t))
    (error : ε < f * finiteRadius K) :
    ∀ t, LocallyOptimal spr score t ↔ t = truth := by
  have hp : 0 < finiteRadius K :=
    (by linarith [(radius_bounds 4 K (by decide) hK).1] : 0 < radius K).trans
      (joint_bounds K K hK le_rfl).1
  have onlyTruth (t : Tree) (ht : LocallyOptimal spr score t) : t = truth := by
    by_contra ne
    obtain ⟨k,w,hk,kn,fw,move⟩ := moves t ne
    have h : finiteRadius K ≤ (if k < 4 then radius k else jointRadius k) := by
      split
      · exact (min_le_left _ _).trans (radius_bounds k 3 hk (by omega)).2.1
      · exact (joint_bounds k K (by omega) kn).2.1
    obtain ⟨u,hu,better⟩ := move (error.trans_le (mul_le_mul fw h hp.le (hf.le.trans fw)))
    exact (not_lt.mpr (ht _ hu)) better
  obtain ⟨m, _, least⟩ := exists_min_image univ score ⟨truth, mem_univ truth⟩
  have opt : LocallyOptimal spr score m := fun u _ => least u (mem_univ u)
  exact fun t => ⟨onlyTruth t, fun eq => (eq.trans (onlyTruth m opt).symm).symm ▸ opt⟩

/-- The directed and paired guarantees have the same limit. -/
theorem radius_limits :
    Tendsto radius atTop (𝓝 (1/3)) ∧ Tendsto finiteRadius atTop (𝓝 (1/3)) := by
  have pow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h (g : ℕ → ℕ) (hg : ∀ n, n/2 ≤ g n) :
      Tendsto (fun n => (1/2:ℝ) ^ g n) atTop (𝓝 0) := by
    apply pow.comp
    exact tendsto_atTop.2 (fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by
      have := hg n
      omega)
  have pr : Tendsto primaryMass atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ)) |>.sub pow).div_const 2
  have se : Tendsto secondaryMass atTop (𝓝 (1/2)) := by
    have one := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
    simpa only [sub_zero,one_mul] using! ((one.sub (h (fun n => n/2) (by intros; omega))).mul
      (one.sub (h (fun n => (n+1)/2) (by intros; omega)))).div_const 2
  have ca : Tendsto cancellation atTop (𝓝 0) :=
    h (fun n => (n+1)/2+3) (by intros; omega)
  have den := (pr.const_mul 2).add se
  have lim : Tendsto jointRadius atTop (𝓝 (1/3)) := by
    convert pr.div (den.sub ca) (by norm_num) using 2
    · rfl
    · norm_num
  refine ⟨?_, ?_⟩
  · convert pr.div den (by norm_num) using 2
    · rfl
    · norm_num
  · have h₃ : (1:ℝ)/3 ≤ radius 3 := (radius_bounds 3 3 (by decide) le_rfl).1.le
    convert (tendsto_const_nhds (x := radius 3)).min lim using 2
    · rfl
    · exact (min_eq_right h₃).symm

end
end BSPRRadius
