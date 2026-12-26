module

public import LogDetInterval.Defs
public import LogDetInterval.Exponential
public import LogDetInterval.Interval

@[expose] public section

namespace LogDetInterval

open scoped BigOperators

private theorem det_transitionProduct {n : ℕ} (path : List (Generator n)) :
    (transitionProduct path).det = Real.exp (-pathLength path) := by
  induction path with
  | nil => simp [transitionProduct, pathLength]
  | cons q path ih =>
    simp only [transitionProduct, List.map_cons, List.prod_cons, Matrix.det_mul, det_exp_trace]
    change Real.exp (Matrix.trace q) * (transitionProduct path).det =
      Real.exp (-(determinantLength q + pathLength path))
    rw [ih, ← Real.exp_add]
    congr 1
    simp [Matrix.trace, determinantLength, add_comm]

/-- Equation (1). Corrected LogDet is the sum of determinant lengths on both paths. -/
theorem corrected_logdet_path {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (left right : List (Generator n)) :
    unscaledCorrectedLogDet p (jointFromPaths p left right) =
      pathLength left + pathLength right := by
  unfold unscaledCorrectedLogDet jointFromPaths
  simp only [Matrix.det_mul, Matrix.det_transpose, det_transitionProduct, Matrix.det_diagonal]
  have hdiag : 0 < ∏ i, p i := Finset.prod_pos (fun i _ => hp.1 i)
  have hleft := Real.exp_pos (-pathLength left)
  have hright := Real.exp_pos (-pathLength right)
  rw [Real.log_mul (mul_pos hleft hdiag).ne' hright.ne',
    Real.log_mul hleft.ne' hdiag.ne', Real.log_exp, Real.log_exp,
    Real.log_prod (fun i _ => (hp.1 i).ne')]
  ring

/-- Theorem 1. Exact product of closed intervals, with reversible realization. -/
theorem attainable_tree_counts {n : ℕ} {E : Type} [Fintype E]
    (p : State n → ℝ) (hp : PositiveDistribution p) (lo hi : ℝ)
    (extrema : PairExtrema p lo hi) (d c : E → ℝ) (hd : ∀ e, 0 ≤ d e) :
    ((∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
      determinantLength (q e) = d e ∧ changeCount p (q e) = c e) ↔
        ∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) ∧
    ((∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) →
      ∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
        Reversible p (q e) ∧ determinantLength (q e) = d e ∧
        changeCount p (q e) = c e) := by
  have reversibleWitness :
      (∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) →
        ∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
          Reversible p (q e) ∧ determinantLength (q e) = d e ∧ changeCount p (q e) = c e := by
    intro h
    have flows (e : E) := flow_attain hp extrema (hd e) (h e).1 (h e).2
    choose s hs hD hC using flows
    refine ⟨fun e => toGenerator p (s e), fun e => ⟨toGenerator_stationary hp (hs e),
      toGenerator_reversible hp (hs e), ?_, ?_⟩⟩
    · exact (toGenerator_counts hp (hs e)).1.trans (hD e)
    · exact (toGenerator_counts hp (hs e)).2.trans (hC e)
  refine ⟨⟨?_, ?_⟩, reversibleWitness⟩
  · rintro ⟨q, hq⟩ e
    obtain ⟨hD, hC⟩ := fromGenerator_counts hp (hq e).1
    rw [(hq e).2.1] at hD
    rw [(hq e).2.2] at hC
    simpa [hD, hC] using flow_count_bounds hp (fromGenerator_sym hp (hq e).1) extrema
  · intro h
    obtain ⟨q, hq⟩ := reversibleWitness h
    exact ⟨q, fun e => ⟨(hq e).1, (hq e).2.2⟩⟩

/-- Theorem 1. Exact local interval with strictly positive off-diagonal rates. -/
theorem attainable_strict_counts {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (lo hi d c : ℝ) (extrema : PairExtrema p lo hi) :
    (∃ q : Generator n, StationaryGenerator p q ∧ PositiveRates q ∧
      determinantLength q = d ∧ changeCount p q = c) ↔
      0 < d ∧ ((lo = hi ∧ c = d * lo) ∨ (d * lo < c ∧ c < d * hi)) := by
  constructor
  · rintro ⟨q, qstat, qpos, qlen, qcnt⟩
    have sym := fromGenerator_sym hp qstat
    have pos := fromGenerator_strict hp qpos
    obtain ⟨len, cnt⟩ := fromGenerator_counts hp qstat
    rw [qlen] at len
    rw [qcnt] at cnt
    have dpos : 0 < d := len ▸ flow_length_pos_of_extrema hp sym extrema pos
    refine ⟨dpos, ?_⟩
    by_cases he : lo = hi
    · have h : d * lo ≤ c ∧ c ≤ d * hi := by simpa [len, cnt] using flow_count_bounds hp sym extrema
      exact Or.inl ⟨he, le_antisymm (by simpa [he] using h.2) h.1⟩
    · obtain ⟨i, j, ij, hlo⟩ := extrema.2.1
      have le : lo ≤ hi := hlo ▸ (extrema.1 i j ij).2
      exact Or.inr (by simpa [len, cnt] using flow_count_strict_bounds hp sym extrema pos (lt_of_le_of_ne le he))
  · rintro ⟨hd, hc⟩
    obtain ⟨s, hs, spos, hD, hC⟩ := flow_attain_strict hp extrema hd hc
    exact ⟨toGenerator p s, toGenerator_stationary hp hs, toGenerator_strict hp spos,
      (toGenerator_counts hp hs).1.trans hD, (toGenerator_counts hp hs).2.trans hC⟩

/-- Theorem 2. A positive length determines the count exactly for two states or uniform frequencies. -/
theorem count_identified_iff {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (d : ℝ) (hd : 0 < d) :
    (∀ q r : Generator n, StationaryGenerator p q → StationaryGenerator p r →
      determinantLength q = d → determinantLength r = d →
      changeCount p q = changeCount p r) ↔ n = 0 ∨ Uniform p := by
  let i₀ : State n := ⟨0, by omega⟩
  let i₁ : State n := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := by
    change 0 < (1 : ℕ)
    omega
  constructor
  · intro hsame
    by_cases hn : n = 0
    · exact Or.inl hn
    · refine Or.inr ?_
      intro i j
      by_contra hij
      have ij : i ≠ j := fun e => hij (congrArg p e)
      have hcard : ({i, j} : Finset (State n)).card < (Finset.univ : Finset (State n)).card := by
        simp only [Finset.card_pair ij, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      let s := singlePair i k (d / 2 / pairWeight p i k)
      let t := singlePair j k (d / 2 / pairWeight p j k)
      have ss : SymmetricFlow s := singlePair_sym i k (Ne.symm hk.1)
        (div_nonneg (div_nonneg hd.le (by norm_num)) (pairWeight_pos hp i k).le)
      have ts : SymmetricFlow t := singlePair_sym j k (Ne.symm hk.2)
        (div_nonneg (div_nonneg hd.le (by norm_num)) (pairWeight_pos hp j k).le)
      have sl : flowLength p s = d ∧ flowCount s = d * harmonic p i k := singlePair_counts hp i k d
      have tl : flowLength p t = d ∧ flowCount t = d * harmonic p j k := singlePair_counts hp j k d
      have h := hsame (toGenerator p s) (toGenerator p t)
        (toGenerator_stationary hp ss) (toGenerator_stationary hp ts)
        ((toGenerator_counts hp ss).1.trans sl.1) ((toGenerator_counts hp ts).1.trans tl.1)
      rw [(toGenerator_counts hp ss).2, (toGenerator_counts hp ts).2, sl.2, tl.2] at h
      have hh := mul_left_cancel₀ hd.ne' h
      have he : pairWeight p i k = pairWeight p j k := by
        have onei := harmonic_mul_pairWeight hp i k
        have onej := harmonic_mul_pairWeight hp j k
        rw [hh] at onei
        have hn' : harmonic p j k ≠ 0 := by
          intro hz
          simp [hz] at onej
        exact mul_left_cancel₀ hn' (onei.trans onej.symm)
      unfold pairWeight at he
      have hi : (p i)⁻¹ = (p j)⁻¹ := by linarith
      exact hij (inv_injective hi)
  · intro h q r hq hr qD rD
    let v := harmonic p i₀ i₁
    have const (i j : State n) (ij : i < j) : harmonic p i j = v := by
      rcases h with h | h
      · subst n
        have i_eq : i = i₀ := by
          apply Fin.ext
          change i.val = 0
          have ijv : i.val < j.val := ij
          omega
        have j_eq : j = i₁ := by
          apply Fin.ext
          change j.val = 1
          have ijv : i.val < j.val := ij
          omega
        simp [v, i_eq, j_eq]
      · unfold v harmonic
        rw [h i i₀, h j i₁]
    have extrema : PairExtrema p v v := ⟨fun i j hij => by rw [const i j hij]; exact ⟨le_rfl, le_rfl⟩,
      ⟨i₀, i₁, h01, rfl⟩, ⟨i₀, i₁, h01, rfl⟩⟩
    have same (s : Generator n) (hs : StationaryGenerator p s) (hD : determinantLength s = d) :
        changeCount p s = d * v := by
      obtain ⟨l, c⟩ := fromGenerator_counts hp hs
      rw [hD] at l
      have h : d * v ≤ changeCount p s ∧ changeCount p s ≤ d * v := by
        simpa [l, c] using flow_count_bounds hp (fromGenerator_sym hp hs) extrema
      exact le_antisymm h.2 h.1
    exact (same q hq qD).trans (same r hr rD).symm

end LogDetInterval
