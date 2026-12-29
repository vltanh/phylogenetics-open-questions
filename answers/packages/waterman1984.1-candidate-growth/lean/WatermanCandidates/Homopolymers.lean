import WatermanCandidates.Example

namespace WatermanCandidates

theorem adjusted_gap_difference (r : ℝ) (a b : ℕ) :
    adjustedGap r b - adjustedGap r a = ((b : ℝ) - (a : ℝ)) *
      (1 - r + 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1))) := by
  have h := example_gap_difference a b
  unfold adjustedGap
  nlinarith [h]

theorem adjusted_gap_strict_mono (r : ℝ) (hr : r ≤ 1) : StrictMono (adjustedGap r) := by
  intro a b hab
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hden : (0 : ℝ) < 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by positivity
  have hfactor : (0 : ℝ) < 1 - r + 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by linarith
  have h : 0 < adjustedGap r b - adjustedGap r a := by
    rw [adjusted_gap_difference]
    exact mul_pos (sub_pos.mpr hab') hfactor
  linarith

theorem adjusted_gap_law (r : ℝ) (hr : r ≤ 1) : GapLaw (adjustedGap r) := by
  refine ⟨by norm_num [adjustedGap, exampleGap], (adjusted_gap_strict_mono r hr).monotone, ?_⟩
  intro a b
  have h := example_gap_law.subadditive a b
  unfold adjustedGap
  push_cast
  nlinarith

theorem adjusted_gap_strict_unit (r : ℝ) (k : ℕ) (hk : 0 < k) :
    adjustedGap r (k + 1) < adjustedGap r k + adjustedGap r 1 := by
  have h := example_gap_strict_subadditive k 1 hk (by omega)
  unfold adjustedGap
  push_cast
  nlinarith

theorem uniform_cost_potential (r : ℝ) (i j : ℕ) :
    uniformCost r i j = r * ((i : ℝ) + (j : ℝ)) + prefixCost (adjustedGap r) i j := by
  have hn : 2 * min i j + lengthDifference i j = i + j := by
    unfold lengthDifference
    omega
  have he : (2 : ℝ) * (min i j : ℕ) + (lengthDifference i j : ℝ) =
      (i : ℝ) + (j : ℝ) := by exact_mod_cast hn
  have hp := congrArg (fun x : ℝ => r * x) he
  unfold uniformCost prefixCost adjustedGap
  nlinarith [hp]

theorem uniform_alignment_lower_bound {α : Type*} {a b : ℕ → α}
    {δ : α → α → ℝ} (r : ℝ) (hr : r ≤ 1)
    (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) {i j : ℕ} {c : ℝ}
    (h : Alignment a b δ exampleGap i j c) :
    prefixCost (adjustedGap r) i j ≤ c - r * ((i : ℝ) + (j : ℝ)) := by
  have hw := adjusted_gap_law r hr
  induction h with
  | empty => simp [prefixCost, lengthDifference, adjustedGap, exampleGap]
  | @pair i j c h ih =>
      have hd : lengthDifference (i + 1) (j + 1) = lengthDifference i j := by
        unfold lengthDifference
        omega
      simp only [prefixCost, hd] at *
      rw [hpair]
      push_cast
      nlinarith
  | @delete i j c k hk h ih =>
      have hd : lengthDifference (i + k) j ≤ lengthDifference i j + k := by
        unfold lengthDifference
        omega
      have hb : prefixCost (adjustedGap r) (i + k) j ≤
          prefixCost (adjustedGap r) i j + adjustedGap r k :=
        le_trans (hw.monotone hd) (hw.subadditive _ _)
      rw [show adjustedGap r k = exampleGap k - r * (k : ℝ) from rfl] at hb
      push_cast
      nlinarith [hb]
  | @insert i j c k hk h ih =>
      have hd : lengthDifference i (j + k) ≤ lengthDifference i j + k := by
        unfold lengthDifference
        omega
      have hb : prefixCost (adjustedGap r) i (j + k) ≤
          prefixCost (adjustedGap r) i j + adjustedGap r k :=
        le_trans (hw.monotone hd) (hw.subadditive _ _)
      rw [show adjustedGap r k = exampleGap k - r * (k : ℝ) from rfl] at hb
      push_cast
      nlinarith [hb]

theorem uniform_diagonal_alignment {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (r : ℝ) (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) (n : ℕ) :
    Alignment a b δ exampleGap n n (2 * r * (n : ℝ)) := by
  induction n with
  | zero => simpa using (Alignment.empty (a := a) (b := b) (δ := δ) (w := exampleGap))
  | succ n ih =>
      have ht := Alignment.pair ih
      rw [hpair] at ht
      have he : 2 * r * (n : ℝ) + 2 * r = 2 * r * ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [he] at ht
      exact ht

theorem uniform_feasible {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (r : ℝ) (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) (i j : ℕ) :
    Alignment a b δ exampleGap i j (uniformCost r i j) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hk : 0 < j - i := by omega
    have hn : i + (j - i) = j := by omega
    have hd : lengthDifference i j = j - i := by unfold lengthDifference; omega
    simpa [uniformCost, hd, hn, Nat.min_eq_left (Nat.le_of_lt hij)] using
      (Alignment.insert (j - i) hk (uniform_diagonal_alignment a b δ r hpair i))
  · subst j
    simpa [uniformCost, lengthDifference, exampleGap] using
      uniform_diagonal_alignment a b δ r hpair i
  · have hk : 0 < i - j := by omega
    have hn : j + (i - j) = i := by omega
    have hd : lengthDifference i j = i - j := by unfold lengthDifference; omega
    simpa [uniformCost, hd, hn, Nat.min_eq_right (Nat.le_of_lt hij)] using
      (Alignment.delete (i - j) hk (uniform_diagonal_alignment a b δ r hpair j))

/-- Paper Theorem 7(a): actual optimum with constant available pairing cost. -/
theorem uniform_optimum {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) (i j : ℕ) :
    IsOptimum a b δ exampleGap i j (uniformCost r i j) := by
  refine ⟨uniform_feasible a b δ r hpair i j, ?_⟩
  intro c hc
  have h := uniform_alignment_lower_bound r hr1 hpair hc
  rw [uniform_cost_potential]
  linarith

theorem uniform_horizontal_shift (r : ℝ) (i j k : ℕ) (hk : k < j) :
    uniformCost r i k + exampleGap (j - k) =
      r * ((i : ℝ) + (j : ℝ)) +
        (prefixCost (adjustedGap r) i k + adjustedGap r (j - k)) := by
  have hn : k + (j - k) = j := by omega
  have he : (k : ℝ) + ((j - k : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hn
  have hp := congrArg (fun x : ℝ => r * x) he
  rw [uniform_cost_potential]
  unfold adjustedGap
  nlinarith [hp]

/-- Paper Theorem 7(b): the shifted horizontal expression is an attained actual minimum. -/
theorem uniform_horizontal_minimum (r : ℝ) (hr : r ≤ 1) (i j : ℕ) (hj : 0 < j) :
    IsLeast (uniformHorizontalChoices r i j) (uniformHorizontalCost r i j) := by
  have h := horizontal_minimum (adjusted_gap_law r hr) i j hj
  constructor
  · rcases h.1 with ⟨k, hk, he⟩
    refine ⟨k, hk, ?_⟩
    rw [uniform_horizontal_shift r i j k hk]
    unfold uniformHorizontalCost
    rw [he]
  · rintro c ⟨k, hk, rfl⟩
    have hb := h.2 ⟨k, hk, rfl⟩
    rw [uniform_horizontal_shift r i j k hk]
    unfold uniformHorizontalCost
    exact add_le_add_right hb _

theorem uniform_new_candidate_iff (r : ℝ) (i l : ℕ) :
    UniformNewCandidate r i l ↔ NewCandidate (adjustedGap r) i l := by
  have he := uniform_horizontal_shift r i (l + 1) l (by omega)
  have hgap : l + 1 - l = 1 := by omega
  rw [hgap] at he
  unfold UniformNewCandidate uniformHorizontalCost
  rw [he]
  exact add_left_cancel_iff

/-- Paper Theorem 7(c): full mismatch homopolymers have the same historical candidate sets. -/
theorem uniform_candidate_set_exact (r : ℝ) (i m : ℕ) :
    uniformCandidateSet r i m = Finset.range (min (i + 1) m) := by
  have he : uniformCandidateSet r i m = candidateSet (adjustedGap r) i m := by
    ext l
    simp only [uniformCandidateSet, candidateSet, Finset.mem_filter]
    rw [uniform_new_candidate_iff]
  rw [he]
  exact candidate_set_exact (adjusted_gap_strict_unit r) i m

theorem uniform_candidate_count (r : ℝ) (i m : ℕ) :
    (uniformCandidateSet r i m).card = min (i + 1) m := by
  rw [uniform_candidate_set_exact]
  simp

theorem uniform_strict_newborn (r : ℝ) (hr : r ≤ 1) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    uniformCost r i l + exampleGap 1 < uniformCost r i k + exampleGap (l + 1 - k) := by
  have he := uniform_horizontal_shift r i (l + 1) l (by omega)
  have hg : l + 1 - l = 1 := by omega
  rw [hg] at he
  rw [he, uniform_horizontal_shift r i (l + 1) k (by omega)]
  exact add_lt_add_right (strict_newborn (adjusted_gap_strict_mono r hr) i l k hli hkl) _

theorem uniform_newer_dominates (r : ℝ) (hr : r ≤ 1) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    uniformCost r i l + exampleGap (j - l) < uniformCost r i k + exampleGap (j - k) := by
  rw [uniform_horizontal_shift r i j l hlj,
    uniform_horizontal_shift r i j k (by omega)]
  exact add_lt_add_right (newer_dominates (adjusted_gap_strict_mono r hr) i l k j hli hkl hlj) _

end WatermanCandidates
