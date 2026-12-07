module

public import TerminalGapTilt.Core

@[expose] public section

open scoped BigOperators

namespace TerminalGapTilt

private theorem transpose_injective : Function.Injective Move.transpose := by
  intro a b h
  cases a <;> cases b <;> simp [Move.transpose] at h ⊢

private theorem transpose_eq_match (x : Move) : x.transpose = .matchBoth ↔ x = .matchBoth := by
  cases x <;> simp [Move.transpose]

private theorem runCount_transpose (w : Word) (old : Option Move) :
    runCount (old.map Move.transpose) (w.map Move.transpose) = runCount old w := by
  induction w generalizing old with
  | nil => rfl
  | cons x xs h =>
    have he : old.map Move.transpose = some x.transpose ↔ old = some x := by
      cases old with
      | none => simp
      | some y => simp [transpose_injective.eq_iff]
    have hr : runCount (some x.transpose) (xs.map Move.transpose) = runCount (some x) xs :=
      h (some x)
    simp only [List.map_cons, runCount, ne_eq, he, transpose_eq_match, hr]

private theorem leading_transpose (w : Word) :
    leading (w.map Move.transpose) = (leading w).map Move.transpose := by
  unfold leading
  rw [List.takeWhile_map]
  congr 2
  funext x
  cases x <;> rfl

/-- Exchanging the endpoints preserves the number of terminal gap runs. -/
theorem terminal_transpose (w : Word) :
    terminalRuns (w.map Move.transpose) = terminalRuns w := by
  have hm : Move.matchBoth ∈ w.map Move.transpose ↔ Move.matchBoth ∈ w := by
    simp [List.mem_map, transpose_eq_match]
  have hrun (u : Word) : runCount none (u.map Move.transpose) = runCount none u :=
    runCount_transpose u none
  simp only [terminalRuns, hm, leading_transpose, ← List.map_reverse, hrun]

private theorem runCount_le_length (w : Word) (old : Option Move) :
    runCount old w ≤ w.length := by
  induction w generalizing old with
  | nil => rfl
  | cons x xs h =>
    specialize h (some x)
    simp only [runCount, List.length_cons]
    split <;> omega

private theorem leading_length_le (l r : Word) :
    (leading (l ++ .matchBoth :: r)).length ≤ l.length := by
  induction l with
  | nil => simp [leading]
  | cons x xs h => cases x <;> simp [leading] at h ⊢ <;> omega

/-- A terminal gap run consumes at least one alignment column. -/
theorem terminalRuns_le_length (w : Word) : terminalRuns w ≤ w.length := by
  unfold terminalRuns
  split
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem ‹_›
    have hl := (runCount_le_length _ none).trans (leading_length_le l r)
    have hr := (runCount_le_length _ none).trans (leading_length_le r.reverse l.reverse)
    rw [List.length_reverse] at hr
    have he : (l ++ .matchBoth :: r).reverse = r.reverse ++ .matchBoth :: l.reverse := by
      simp [List.reverse_append, List.append_assoc]
    rw [he, List.length_append, List.length_cons]
    omega
  · exact runCount_le_length w none

theorem endpoints_transpose (w : Word) :
    endpoints (w.map Move.transpose) = (endpoints w).swap := by
  have h₁ : Move.first ∘ Move.transpose = Move.second := by
    funext x
    cases x <;> rfl
  have h₂ : Move.second ∘ Move.transpose = Move.first := by
    funext x
    cases x <;> rfl
  simp [endpoints, List.map_map, h₁, h₂, Prod.swap]

private theorem wordWeight_nonneg {S : Type} [Fintype S] {H : HMM S}
    (valid : validHMM H) (w : Word) : 0 ≤ wordWeight H w := by
  classical
  have hs (path : List S) (i : S) : 0 ≤ suffixWeight H i path := by
    induction path generalizing i with
    | nil => exact (valid.2.1 i).2
    | cons j rest h => exact mul_nonneg (valid.2.2.1 i j) (h j)
  have hp (path : List S) : 0 ≤ pathWeight H path := by
    cases path with
    | nil => exact valid.1
    | cons i rest => exact mul_nonneg (valid.2.1 i).1 (hs rest i)
  exact Finset.sum_nonneg (fun path _ => by split <;> first | exact hp _ | exact le_rfl)

private theorem totalAt_one {S : Type} [Fintype S] (H : HMM S) (n : ℕ) :
    totalAt H 1 n = ∑ word : Fin n → Move, wordWeight H (List.ofFn word) := by
  simp [totalAt, tiltWeight]

/-- A geometric tail gives a sufficient interval of finite positive normalizers. -/
theorem geometric_normalizer {S : Type} [Fintype S] (H : HMM S) (eta C rho : ℝ)
    (base : proper H) (tail : geometricTail H C rho)
    (_hC : 0 ≤ C) (hRho : 0 < rho ∧ rho < 1) (hEta : 1 ≤ eta ∧ eta * rho < 1) :
    Summable (totalAt H eta) ∧ 0 < normalizer H eta := by
  have heta : 0 ≤ eta := zero_le_one.trans hEta.1
  have hbase (n : ℕ) : 0 ≤ totalAt H 1 n := by
    rw [totalAt_one]
    exact Finset.sum_nonneg (fun _ _ => wordWeight_nonneg base.1 _)
  have hsum (n : ℕ) : totalAt H 1 n ≤ C * rho ^ n := by
    have hs : Summable (fun j : ℕ => if n ≤ j then totalAt H 1 j else 0) :=
      base.2.1.of_nonneg_of_le (fun j => by split <;> first | exact hbase j | exact le_rfl)
        (fun j => by split <;> first | exact le_rfl | exact hbase j)
    exact (calc
      totalAt H 1 n = (if n ≤ n then totalAt H 1 n else 0) := by simp
      _ ≤ _ := hs.le_tsum n (fun j _ => by split <;> first | exact hbase j | exact le_rfl)
      _ ≤ C * rho ^ n := tail n)
  have hnon (n : ℕ) : 0 ≤ totalAt H eta n :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (wordWeight_nonneg base.1 _) (pow_nonneg heta _))
  have hbound (n : ℕ) : totalAt H eta n ≤ C * (eta * rho) ^ n := by
    calc
      totalAt H eta n ≤ ∑ w : Fin n → Move, wordWeight H (List.ofFn w) * eta ^ n :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hEta.1 (by simpa only [List.length_ofFn] using terminalRuns_le_length (List.ofFn w)))
          (wordWeight_nonneg base.1 _)
      _ = totalAt H 1 n * eta ^ n := by rw [← Finset.sum_mul, totalAt_one]
      _ ≤ (C * rho ^ n) * eta ^ n := mul_le_mul_of_nonneg_right (hsum n) (pow_nonneg heta _)
      _ = C * (eta * rho) ^ n := by rw [mul_pow]; ring
  have hg := (summable_geometric_of_lt_one (mul_nonneg heta hRho.1.le) hEta.2).mul_left C
  have hs := hg.of_nonneg_of_le hnon hbound
  have hpoint (n : ℕ) : totalAt H 1 n ≤ totalAt H eta n := by
    rw [totalAt_one]
    exact Finset.sum_le_sum (fun w _ => by
      dsimp [tiltWeight]
      calc
        wordWeight H (List.ofFn w) = wordWeight H (List.ofFn w) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hEta.1) (wordWeight_nonneg base.1 _))
  have hge : 1 ≤ normalizer H eta := by
    rw [← base.2.2]
    exact base.2.1.tsum_le_tsum hpoint hs
  exact ⟨hs, zero_lt_one.trans_le hge⟩

/-- The pairwise odds are multiplied by the ratio of the terminal-run tilts. -/
theorem odds_multiplier {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (a b : Word) (etaPositive : 0 < eta) (normal : 0 < normalizer H eta)
    (ha : 0 < wordWeight H a) (hb : 0 < wordWeight H b) :
    (normalizedWord H eta a / normalizedWord H eta b) / (wordWeight H a / wordWeight H b) =
      eta ^ terminalRuns a / eta ^ terminalRuns b := by
  unfold normalizedWord tiltWeight
  field_simp [normal.ne', ha.ne', hb.ne', (pow_pos etaPositive (terminalRuns b)).ne']

/-- The normalized word law has total mass one, summing first by column length. -/
theorem normalized_word_total {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (hs : Summable (totalAt H eta)) (hz : 0 < normalizer H eta) :
    HasSum (fun n : ℕ => ∑ w : Fin n → Move, normalizedWord H eta (List.ofFn w)) 1 := by
  have he (n : ℕ) :
      (∑ w : Fin n → Move, normalizedWord H eta (List.ofFn w)) =
        totalAt H eta n / normalizer H eta := by
    simp only [normalizedWord, totalAt, Finset.sum_div]
  simp only [he]
  convert (hs.div_const (normalizer H eta)).hasSum using 1
  rw [tsum_div_const]
  exact (div_self hz.ne').symm

theorem normalized_word_transpose {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (sym : symmetric H) (w : Word) :
    normalizedWord H eta (w.map Move.transpose) = normalizedWord H eta w := by
  simp only [normalizedWord, tiltWeight, sym w, terminal_transpose]

/-- Transposition interchanges the two fixed endpoint lengths without changing their mass. -/
theorem endpoint_mass_transpose {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (sym : symmetric H) (n m : ℕ) :
    endpointMass H eta n m = endpointMass H eta m n := by
  have hinv : Function.Involutive Move.transpose := by intro x; cases x <;> rfl
  let π := hinv.toPerm Move.transpose
  unfold endpointMass
  rw [Nat.add_comm n m]
  apply Finset.sum_congr rfl
  intro l _
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin l => π))
  intro f
  change (if endpoints (List.ofFn f) = (n, m) then tiltWeight H eta (List.ofFn f) else 0) =
    (if endpoints (List.ofFn (Move.transpose ∘ f)) = (m, n) then
      tiltWeight H eta (List.ofFn (Move.transpose ∘ f)) else 0)
  rw [← List.map_ofFn]
  have he : (endpoints (List.ofFn f)).swap = (m, n) ↔ endpoints (List.ofFn f) = (n, m) :=
    Prod.swap_inj (p := endpoints (List.ofFn f)) (q := (n, m))
  simp only [endpoints_transpose, he, tiltWeight, sym (List.ofFn f), terminal_transpose]

end TerminalGapTilt
