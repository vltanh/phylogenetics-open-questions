module

public import GuideDuration.Mixture
public import GuideDuration.Paths

public section

namespace GuideDuration

open Finset Choice
open scoped Classical

private def streak (h : ℕ) {t : ℕ} (path : Fin t → Choice) : Prop :=
  ∀ i, h ≤ i.val + 1 → path i = worst

private lemma streak_endpoint (h t : ℕ) (path : Fin t → Choice) (ht : h ≤ t)
    (all : streak h path) : endpoint path = worst := by
  cases t with
  | zero => rfl
  | succ k => exact all (Fin.last k) ht

private lemma streak_step (h t : ℕ) (ht : h ≤ t) (path : Fin t → Choice) (x : Choice) :
    streak h (Fin.snoc (α := fun _ => Choice) path x) ↔ streak h path ∧ x = worst := by
  constructor
  · intro all
    refine ⟨fun i h' => ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using all i.castSucc h'
    · simpa only [Fin.snoc_last] using all (Fin.last t) (Nat.le_succ_of_le ht)
  · rintro ⟨all, rfl⟩ i hi
    induction i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ => Choice) worst path
    | cast i => rw [Fin.snoc_castSucc]; exact all i hi

private lemma streak_base (p : Law) (hp : IsLaw p) (r : ℚ) (hi : r ≤ 1) (h : ℕ) :
    p worst ≤ ∑ path : Fin h → Choice, historyWeight p r path *
      (if streak h path then 1 else 0) := by
  have u : p worst ≤ 1 := hp.2 ▸ single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ worst)
  cases h with
  | zero =>
    simpa [streak,historyWeight] using u
  | succ h =>
    have e (path : Fin (h+1) → Choice) :
        streak (h+1) path ↔ path (Fin.last h) = worst := by
      refine ⟨fun all => all _ (le_refl _), ?_⟩
      intro last i hi'
      have : i = Fin.last h := Fin.ext (by rw [Fin.val_last]; omega)
      exact this ▸ last
    simp only [e]
    rw [history_marginal p hp r _ (Fin.last h) (fun x => if x = worst then 1 else 0)]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (sub_nonneg.mpr hi) _) (sub_nonneg.mpr u))

private lemma streak_prob (p : Law) (hp : IsLaw p) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (h n : ℕ) :
    p worst * (1-r+r*p worst)^n ≤
      ∑ path : Fin (h+n) → Choice, historyWeight p r path *
        (if streak h path then 1 else 0) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]; exact streak_base p hp r hi h
  | succ n ih =>
    have hn := Nat.le_add_right h n
    have pos := add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo (hp.1 worst))
    rw [pow_succ, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih pos).trans_eq ?_
    refine Eq.trans ?_ (sum_extend (n := h+n) fun path => historyWeight p r path *
      (if streak h path then 1 else 0)).symm
    rw [sum_mul]
    apply sum_congr rfl
    intro path _
    simp only [extend_weight, streak_step h (h+n) hn]
    by_cases hs : streak h path
    · simp [hs, streak_endpoint h (h+n) path hn hs, kernel]
    · simp [hs]

private lemma streak_forces (h n : ℕ) (hn : 0 < n) (path : Fin (h+n) → Choice)
    (all : streak h path) (i : Choice)
    (opt : frequency (burn := h) (samples := n) path worst ≤
      frequency (burn := h) (samples := n) path i) : i = worst := by
  have e (j : Fin n) :
      path ⟨h+j.val, Nat.add_lt_add_left j.isLt h⟩ = worst := all _ (by simp; omega)
  by_contra ne
  simp [frequency, e, Ne.symm ne, hn.ne'] at opt

/-- Staying at the initial label throughout the retained window forces positive
regret, regardless of the burn-in and the tie rule. -/
theorem modal_regret_lower (p : Law) (hp : IsLaw p) (hw : p worst ≤ p best)
    (hg : p guide ≤ p best) (h n : ℕ) (hn : 0 < n) (r : ℚ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (pick : (Fin (h+n) → Choice) → Choice)
    (modal : ∀ path, frequency (burn := h) (samples := n) path worst ≤
      frequency (burn := h) (samples := n) path (pick path)) :
    (p best - p worst) * (p worst * (1-r+r*p worst)^n) ≤
      ∑ path, historyWeight p r path * (p best - p (pick path)) := by
  refine (mul_le_mul_of_nonneg_left (streak_prob p hp r lo hi h n) (sub_nonneg.mpr hw)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro path _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (history_nonneg p hp r lo hi path)
  by_cases hs : streak h path
  · rw [ite_eq_left hs, mul_one, streak_forces h n hn path hs _ (modal path)]
  · rw [ite_eq_right hs, mul_zero]
    apply sub_nonneg.mpr
    cases pick path <;> first | assumption | exact le_rfl

end GuideDuration
