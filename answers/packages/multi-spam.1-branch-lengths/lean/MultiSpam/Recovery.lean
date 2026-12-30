import MultiSpam.Probability

namespace MultiSpam

open scoped BigOperators
open Classical

noncomputable section

theorem block_score_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S)
    (i : I) (z : V → S) (a b : V) :
    blockScore s offset (Function.update x i z) a b =
      remainder s offset x i a b + s (z a) (z b) := by
  rw [block_score_split s offset (Function.update x i z) i]
  simp [remainder]
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.update_of_ne j.property]

theorem block_accepts_replace {I V S : Type*} [Fintype I] [DecidableEq I]
    (s : S → S → ℤ) (t : ℤ) (offset : V → V → ℤ)
    (x : I → V → S) (i : I) (z : V → S) :
    blockAccepts s t offset (Function.update x i z) ↔
      accepts s t (remainder s offset x i) z := by
  unfold blockAccepts accepts
  simp_rw [block_score_replace]

/-- The fast rule is exactly the complete fiber of the observable block gate. -/
theorem keep_iff_all_replacements {I V S : Type*}
    [Fintype I] [Fintype V] [Nonempty V] [DecidableEq I]
    (s : S → S → ℤ) (minimum t : ℤ)
    (hs : ∀ a b, s a b = s b a) (lower : ∀ a b, minimum ≤ s a b)
    (u v : S) (huv : u ≠ v) (attains : s u v = minimum)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) :
    keep s minimum t offset x i ↔
      ∀ z, blockAccepts s t offset (Function.update x i z) := by
  unfold keep
  rw [← complete_fiber_iff s minimum t (remainder s offset x i)
    (remainder_symmetric s hs offset ho x i) hs lower u v huv attains]
  simp only [completeFiber, block_accepts_replace]

/-- Exact feasibility threshold, including an arbitrary fixed common seed offset. -/
theorem dna_safe_rest_exists_iff {V : Type*} [Nontrivial V]
    (n : ℕ) (t c : ℤ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) t (fun a b => c + ∑ j, score (x j a) (x j b))) ↔
      t + 125 ≤ c + 100 * n := by
  classical
  constructor
  · rintro ⟨x, a, ha⟩
    obtain ⟨b, hba⟩ := exists_ne a
    have hupper : (∑ j : Fin n, score (x j a) (x j b)) ≤ 100 * (n : ℤ) := by
      calc
        _ ≤ ∑ _j : Fin n, (100 : ℤ) := Finset.sum_le_sum (fun j _ => (score_bounds _ _).2)
        _ = _ := by simp; ring
    have h := ha b hba
    dsimp only at h
    omega
  · intro h
    refine ⟨fun _ _ => .C, Classical.arbitrary V, ?_⟩
    intro b _
    simp only [score]
    simpa [mul_comm] using h

theorem dna_three_columns_sharp {V : Type*} [Nontrivial V] (n : ℕ) :
    (∃ x : Fin n → V → Base,
      safeMargin (-125) 1 (fun a b => ∑ j, score (x j a) (x j b))) ↔ 2 ≤ n := by
  have h := dna_safe_rest_exists_iff (V := V) n 1 0
  simp only [zero_add] at h
  rw [h]
  omega

theorem all_high_margin_columns_kept {I V : Type*} [Fintype I]
    (t : ℤ) (offset : V → V → ℤ) (x : I → V → Base)
    (a : V) (ha : ∀ b, b ≠ a → t + 225 ≤ blockScore score offset x a b) :
    ∀ i, keep score (-125) t offset x i := by
  intro i
  refine ⟨a, ?_⟩
  intro b hba
  have h := ha b hba
  rw [block_score_split score offset x i] at h
  have hu := (score_bounds (x i a) (x i b)).2
  omega

theorem jc_inverse (length : ℝ) : jcInverse (jcMismatch length) = length := by
  unfold jcInverse jcMismatch
  have h : (1 - 4 * ((3 / 4 : ℝ) * (1 - Real.exp (-4 * length / 3))) / 3) =
      Real.exp (-4 * length / 3) := by ring
  rw [h, Real.log_exp]
  ring

theorem retained_jc_distance {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (a b : V) (length : ℝ) (hJC : siteMean p (mismatch a b) = jcMismatch length)
    (hden : selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (fun _ => 1)) ≠ 0) :
    jcInverse (selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (mismatch a b)) /
      selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1))) = length := by
  rw [pooled_recovery s minimum t lower offset p hp (mismatch a b) hden, hJC, jc_inverse]

/-- Classical quartet branch inversion, included to expose exactly what downstream
    metric reconstruction needs; no novelty is claimed for this identity. -/
theorem quartet_branch_inverse (a b c d e : ℝ) :
    recoverQuartet (quartetDistances a b c d e) = ![a, b, c, d, e] := by
  funext i
  fin_cases i <;> norm_num [recoverQuartet, quartetDistances] <;> ring

theorem quartet_branch_identifiable (a b c d e a' b' c' d' e' : ℝ)
    (h : quartetDistances a b c d e = quartetDistances a' b' c' d' e') :
    ![a, b, c, d, e] = ![a', b', c', d', e'] := by
  rw [← quartet_branch_inverse a b c d e,
    ← quartet_branch_inverse a' b' c' d' e', h]

end
end MultiSpam
