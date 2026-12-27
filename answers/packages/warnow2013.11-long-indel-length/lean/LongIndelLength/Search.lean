module

public import LongIndelLength.Determinant
public import LongIndelLength.Concentration

@[expose] public section

namespace LongIndelLengthProof

open LongIndelLength MeasureTheory Finset

private theorem union_bound {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : J → Set Ω)
    (F : Set Ω) (h : ∀ ω ∈ F, ∃ j, ω ∈ E j) (c : ℝ) (he : ∀ j, P.real (E j) ≤ c) :
    P.real F ≤ Fintype.card J * c := by
  have hs : F ⊆ ⋃ j, E j := fun ω hω => Set.mem_iUnion.mpr (h ω hω)
  apply (measureReal_mono hs).trans
  apply (measureReal_iUnion_fintype_le E).trans
  simpa using sum_le_sum (s := univ) (fun j _ => he j)

/-- Conditional pair error for a data-dependent maximizer of the joint determinant. -/
theorem search_logdet_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] {q T : ℕ} (hq : 2 ≤ q) (hT : 0 < T)
    (Q : JointTable q) (hQ : jointProbability Q)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hgood : ∃ i, r i = 1)
    (A : Ω → I → JointTable q) (hA : ∀ ω i, jointProbability (A ω i))
    (hpath : ∀ i a b, pathFrequency P T (fun ω => A ω i a b) (independentMix Q (r i) a b))
    (z : Ω → I) (hz : ∀ ω i, (A ω i).det ≤ (A ω (z ω)).det)
    (rho w : ℝ) (hRho : 0 < rho) (hW : 0 < w) (hFloor : rho ≤ Q.det) :
    P.real {ω | ¬(0 < (A ω (z ω)).det ∧ |logDet Q - logDet (A ω (z ω))| ≤ w/4)} ≤
      searchFailure (Fintype.card I) q T (entryTolerance q rho w) := by
  let u := entryTolerance q rho w
  have hu : 0 ≤ u := by
    have he : 0 ≤ 1 - Real.exp (-w/4) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    unfold u entryTolerance
    positivity
  let E := fun x : I × Fin q × Fin q =>
    {ω | u ≤ |independentMix Q (r x.1) x.2.1 x.2.2 - A ω x.1 x.2.1 x.2.2|}
  have he (x : I × Fin q × Fin q) : P.real (E x) ≤ 2 * Real.exp (-(T:ℝ)*u^2) :=
    path_frequency_bound P hT _ _ _ hu (hpath x.1 x.2.1 x.2.2)
  apply le_trans (union_bound P E _ ?_ _ he)
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, searchFailure, u]
    exact le_of_eq (by ring)
  intro ω hω
  by_contra! hnone
  apply hω
  apply selected_logdet hq Q hQ r hr hgood (A ω) (hA ω) (z ω) (hz ω) rho w hRho hW hFloor
  intro i a b
  exact (lt_of_not_ge (hnone (i,a,b))).le

private theorem choose_exp {N d : ℕ} (hd : d ≤ N) (x : ℝ) (hx : 0 < x) :
    (N.choose d : ℝ) ≤ Real.exp (N*x - d * Real.log x) := by
  rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hx,
    le_div_iff₀ (by positivity : 0 < x^d)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N)
  rw [add_pow]
  have hs : d ∈ range (N+1) := mem_range.mpr (by omega)
  simpa [mul_comm] using single_le_sum (f := fun m => x^m * (1:ℝ)^(N-m) * N.choose m)
    (fun _ _ => by positivity) hs

private theorem subsequence_exp {N T L : ℕ} (hT : T ≤ N) (κ : ℝ) (hk : 0 < κ)
    (hk' : κ < 1) (hl : (1-κ)*L ≤ T) (hu : (N:ℝ) ≤ (1+κ)*L) :
    (N.choose T : ℝ) ≤ Real.exp (L * searchCost κ / 2) := by
  let x := 2*κ/(1+κ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := by rw [div_le_iff₀ (by positivity : 0 < 1 + κ)]; linarith
  rw [← Nat.choose_symm hT]
  apply (choose_exp (Nat.sub_le _ _) x hx).trans
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_sub hT]
  have hs : searchCost κ = 4 * κ * (1 - Real.log x) := by
    unfold searchCost
    rw [show Real.exp 1 * (1 + κ) / (2 * κ) = Real.exp 1 / x by unfold x; field_simp,
      Real.log_div (Real.exp_pos _).ne' hx.ne', Real.log_exp]
  rw [hs]
  have hxN : N*x ≤ 2*κ*L := (mul_le_mul_of_nonneg_right hu hx.le).trans_eq
    (by unfold x; field_simp)
  have hd : (N:ℝ) - T ≤ 2*κ*L := by linarith
  linarith [mul_le_mul_of_nonpos_right hd (Real.log_nonpos hx.le hx')]

private theorem subset_count (N T : ℕ) :
    Fintype.card {s : Finset (Fin N) // s.card = T} = N.choose T := by
  rw [Fintype.card_subtype]
  have he : (univ.filter (fun s : Finset (Fin N) => s.card = T)) = univ.powersetCard T := by
    ext s
    simp
  rw [he, card_powersetCard, card_univ, Fintype.card_fin]

/-- Conditional exponent for all increasing matchings at relative length slack κ. -/
theorem search_exponent {N M T L : ℕ} (hTN : T ≤ N) (hTM : T ≤ M)
    (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1)
    (hl : (1-κ)*L ≤ T) (hu : (N:ℝ) ≤ (1+κ)*L) (hv : (M:ℝ) ≤ (1+κ)*L)
    (q : ℕ) (u : ℝ) :
    searchFailure (Fintype.card (WordMatch N M T)) q T u ≤
      2 * (q:ℝ)^2 * Real.exp (-L*((1-κ)*u^2 - searchCost κ)) := by
  have hc : (Fintype.card (WordMatch N M T) : ℝ) ≤ Real.exp (L*searchCost κ) := by
    unfold WordMatch
    rw [Fintype.card_prod, subset_count, subset_count, Nat.cast_mul]
    apply (mul_le_mul (subsequence_exp hTN κ hk hk' hl hu)
      (subsequence_exp hTM κ hk hk' hl hv) (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add, add_halves]
  unfold searchFailure
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
    (Real.exp_pos _).le).trans
  rw [mul_right_comm 2, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg u)]

end LongIndelLengthProof
