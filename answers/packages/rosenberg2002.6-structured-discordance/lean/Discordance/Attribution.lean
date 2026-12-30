module

public import Discordance.Origin
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {T : Type*} [Fintype T]

lemma mix_row (x y : Joint T) (s u : ℝ) (r t) :
    trueRow (s • x + u • y) r t = s * trueRow x r t + u * trueRow y r t := by
  simp only [trueRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sum_add_distrib, mul_sum]

lemma mix_origin (x y : Joint T) (s u : ℝ) (r) :
    originMass (s • x + u • y) r = s * originMass x r + u * originMass y r := by
  simp only [originMass, mix_row, sum_add_distrib, mul_sum]

omit [Fintype T] in
lemma mix_joint (x y : Joint T) (s u : ℝ) (t z) :
    jointCall (s • x + u • y) t z = s * jointCall x t z + u * jointCall y t z := by
  simp only [jointCall, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sum_add_distrib, mul_sum]

lemma mix_margin (x y : Joint T) (s u : ℝ) (z) :
    marginal (s • x + u • y) z = s * marginal x z + u * marginal y z := by
  simp only [marginal, mix_joint, sum_add_distrib, mul_sum]

variable [DecidableEq T]

lemma mix_loss (x y : Joint T) (s u : ℝ) :
    mismatch (jointCall (s • x + u • y)) = s * mismatch (jointCall x) + u * mismatch (jointCall y) := by
  simp only [mismatch, mix_joint, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> ring

lemma band_convex (a b lo hi : T → ℝ) (R E : ℝ) : Convex ℝ (band a b lo hi R E) := by
  intro x hx y hy s u hs hu hsu
  obtain ⟨hx₀, hx₁, hxp, hxa, hxb, hxR, hxE⟩ := hx
  obtain ⟨hy₀, hy₁, hyp, hya, hyb, hyR, hyE⟩ := hy
  have ble {α β L : ℝ} (hα : α ≤ L) (hβ : β ≤ L) : s*α + u*β ≤ L := by
    apply (add_le_add (mul_le_mul_of_nonneg_left hα hs) (mul_le_mul_of_nonneg_left hβ hu)).trans
    rw [← add_mul, hsu, one_mul]
  refine ⟨fun r t z => add_nonneg (mul_nonneg hs (hx₀ r t z)) (mul_nonneg hu (hy₀ r t z)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mix_margin, sum_add_distrib, ← mul_sum, hx₁, hy₁, mul_one, hsu]
  · intro z
    rw [mix_margin]
    refine ⟨?_, ble (hxp z).2 (hyp z).2⟩
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hxp z).1 hs)
      (mul_le_mul_of_nonneg_left (hyp z).1 hu))
    rw [← add_mul, hsu, one_mul]
  · intro t
    rw [mix_row, hxa, hya, mix_origin]
    ring
  · intro t
    rw [mix_row, hxb, hyb, mix_origin]
    ring
  · rw [mix_origin]
    exact ble hxR hyR
  · rw [mix_loss]
    exact ble hxE hyE

section
omit [DecidableEq T]

lemma row_cont (r : Fin 3) (t : T) : Continuous (fun x : Joint T => trueRow x r t) :=
  continuous_finsetSum _ (fun y _ => by fun_prop)

lemma origin_cont (r : Fin 3) : Continuous (fun x : Joint T => originMass x r) :=
  continuous_finsetSum _ (fun t _ => row_cont r t)

omit [Fintype T] in
lemma call_cont (t y : T) : Continuous (fun x : Joint T => jointCall x t y) := by
  exact continuous_finsetSum _ (fun r _ => by fun_prop)

lemma margin_cont (y : T) : Continuous (fun x : Joint T => marginal x y) :=
  continuous_finsetSum _ (fun t _ => call_cont t y)

end

lemma loss_cont : Continuous (fun x : Joint T => mismatch (jointCall x)) := by
  refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun y _ => ?_
  by_cases h : t = y
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    exact call_cont t y

lemma band_closed (a b lo hi : T → ℝ) (R E : ℝ) : IsClosed (band a b lo hi R E) := by
  unfold band
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
    (IsClosed.and ?_ (IsClosed.and (isClosed_le (origin_cont _) continuous_const)
      (isClosed_le loss_cont continuous_const))))))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun t => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (continuous_finsetSum _ fun y _ => margin_cont y) continuous_const
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => IsClosed.and (isClosed_le continuous_const (margin_cont y))
      (isClosed_le (margin_cont y) continuous_const)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (row_cont 0 t) ((origin_cont 0).mul continuous_const)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (row_cont 1 t) ((origin_cont 1).mul continuous_const)

lemma band_compact (a b lo hi : T → ℝ) (R E : ℝ) : IsCompact (band a b lo hi R E) := by
  have cube : IsCompact (Set.Icc (0 : Joint T) 1) := isCompact_Icc
  apply cube.of_isClosed_subset (band_closed _ _ _ _ _ _)
  intro x hx
  refine ⟨hx.1, fun r t y => ?_⟩
  have hi : x r t y ≤ trueRow x r t :=
    single_le_sum (f := x r t) (fun j _ => hx.1 r t j) (mem_univ y)
  have hj : trueRow x r t ≤ originMass x r :=
    single_le_sum (f := trueRow x r)
      (fun i _ => sum_nonneg (fun j _ => hx.1 r i j)) (mem_univ t)
  exact hi.trans (hj.trans (coordinate_le_one (origin_prob hx.1 hx.2.1) r))

lemma compact_range {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] {F : Set X} {f : X → ℝ}
    (hk : IsCompact F) (hc : Convex ℝ F) (hne : F.Nonempty) (hf : ContinuousOn f F) :
    ∃ l u, l ≤ u ∧ f '' F = Set.Icc l u := by
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn hne hf
  obtain ⟨b, hb, hmax⟩ := hk.exists_isMaxOn hne hf
  refine ⟨f a, f b, hmin hb, Set.Subset.antisymm ?_
    ((Convex.isPreconnected hc).intermediate_value ha hb hf)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hmin hx, hmax hx⟩

omit [DecidableEq T] in
lemma posterior_cont (D : Finset T) (g : Joint T) {F : Set (Joint T)}
    (hpos : ∀ x ∈ F, 0 < ∑ y ∈ D, marginal x y) : ContinuousOn (posterior D g) F := by
  have hc : Continuous (fun x : Joint T => ∑ y ∈ D, ∑ t, ∑ r, g r t y * x r t y) := by fun_prop
  exact hc.continuousOn.div (continuous_finsetSum D (fun y _ => margin_cont y)).continuousOn
    (fun x hx => (hpos x hx).ne')

/-- `thm:attrib` A conditional score on a feasible band attains exactly a closed interval. -/
theorem sharp_attribution (a b lo hi : T → ℝ) (R E : ℝ) (D : Finset T)
    (g : Joint T) (h : (band a b lo hi R E).Nonempty) (hd : 0 < ∑ y ∈ D, lo y) :
    ∃ l u, l ≤ u ∧ posterior D g '' (band a b lo hi R E) = Set.Icc l u := by
  apply compact_range (band_compact _ _ _ _ _ _) (band_convex _ _ _ _ _ _) h
  exact posterior_cont _ _ (fun x hx => hd.trans_le (sum_le_sum fun i _ => (hx.2.2.1 i).1))

/-- `thm:attrib` The same sharpness holds with a supplied exchange fraction. -/
theorem fixed_attribution (a b lo hi : T → ℝ) (R E γ : ℝ) (D : Finset T) (g : Joint T)
    (h : (band a b lo hi R E ∩ {x | fixes γ x}).Nonempty)
    (hd : 0 < ∑ y ∈ D, lo y) :
    ∃ l u, l ≤ u ∧ posterior D g '' (band a b lo hi R E ∩ {x | fixes γ x}) = Set.Icc l u := by
  have hc : IsClosed {x : Joint T | fixes γ x} := isClosed_eq (origin_cont _)
    ((continuous_const.sub (origin_cont _)).mul continuous_const)
  have hv : Convex ℝ {x : Joint T | fixes γ x} := by
    intro x hx y hy s u _ _ hsu
    change fixes γ x at hx
    change fixes γ y at hy
    change fixes γ _
    rw [fixes, mix_origin, mix_origin, hx, hy]
    linear_combination γ * hsu
  apply compact_range ((band_compact _ _ _ _ _ _).inter_right hc)
    ((band_convex _ _ _ _ _ _).inter hv) h
  exact posterior_cont _ _ (fun x hx => hd.trans_le (sum_le_sum fun i _ => (hx.1.2.2.1 i).1))

end Discordance.Proof
