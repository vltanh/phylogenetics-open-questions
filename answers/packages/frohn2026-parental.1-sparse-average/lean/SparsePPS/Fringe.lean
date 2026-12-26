module

public import SparsePPS.FringeDefs
public import SparsePPS.Average

open scoped Classical

@[expose] public noncomputable section

namespace SparsePPS

open Finset

theorem fork_test {q : ℕ} (l r : Tree q) (a b : Fin q)
    (ha : a ∈ states l) (hb : b ∈ states l)
    (ha' : a ∈ states (.fork l r)) (hb' : b ∈ states (.fork l r)) :
    a ∈ states r ↔ b ∈ states r := by
  by_cases hd : Disjoint (states l) (states r)
  · exact iff_of_false (disjoint_left.mp hd ha) (disjoint_left.mp hd hb)
  rw [states, ite_eq_right hd] at ha' hb'
  exact iff_of_true (mem_inter.mp ha').2 (mem_inter.mp hb').2

private lemma choose_bound (q i : ℕ) (hi : 0 < i) (hq : i < q) : q ≤ q.choose i := by
  induction q generalizing i with
  | zero => omega
  | succ q ih =>
    cases i with
    | zero => omega
    | succ i =>
      by_cases h : i = 0
      · simp [h]
      rw [Nat.choose_succ_succ]
      exact Nat.add_le_add (ih i (by omega) (by omega)) (Nat.choose_pos (by omega))

private lemma full_estimate {q : ℕ} {t : Tree q} {P : FiniteLaw}
    (hq : 2 ≤ q) (h : SizeLaw t P) :
    (∀ i ∈ P.support, 0 < i ∧ i ≤ q) ∧ massFull q P ≤ 1 / (q : ℚ) := by
  induction h with
  | @tip P a h =>
    constructor
    · intro i hi
      rw [h i hi]
      omega
    unfold massFull
    refine P.maxima fun i hi => ?_
    rw [h i hi, ite_eq_right (show 1 ≠ q by omega)]
    positivity
  | stem _ ih => exact ih
  | @fork l r L R P h g hs hm ih ih' =>
    refine ⟨hs, hm.le.trans (L.maxima fun i hi => ?_)⟩
    by_cases he : i = q
    · refine le_trans (b := massFull q R) ?_ ih'.2
      unfold massFull
      refine R.mono fun j hj => ?_
      have := (ih'.1 j hj).1
      simp [mergedFull, he, this.ne']
    obtain ⟨hi₁,hi₂⟩ := ih.1 i hi
    refine R.maxima fun j _ => ?_
    rw [mergedFull, ite_eq_right (fun h => he h.1)]
    split
    · have hq' : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
      exact one_div_le_one_div_of_le hq' (by exact_mod_cast choose_bound q i hi₁ (by omega))
    positivity

theorem sibling_bound {q : ℕ} (t : Tree q) (P : FiniteLaw) (hq : 2 ≤ q) (h : SizeLaw t P) :
    massFull q P ≤ 1 / (q : ℚ) ∧
    2*((q : ℚ)-1)/(q : ℚ)^2 ≤ mean P (separates q) := by
  obtain ⟨hs,hf⟩ := full_estimate hq h
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℚ) := by linarith
  have hq1 : 0 < (q : ℚ)-1 := by linarith
  refine ⟨hf, ?_⟩
  have hle : mean P (fun i => (2/(q : ℚ))*(1+(-1)*(if i = q then 1 else 0))) ≤
      mean P (separates q) := by
    refine P.mono fun i hi => ?_
    by_cases he : i = q
    · simp [he, separates]
    obtain ⟨hi₁,hi₂⟩ := hs i hi
    have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi₁
    have hi'' : (i : ℚ)+1 ≤ q := by exact_mod_cast (show i+1 ≤ q by omega)
    rw [ite_eq_right he, separates]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr hi'')]
  rw [P.scale, P.add, P.const, P.scale] at hle
  refine le_trans ?_ hle
  unfold massFull at hf
  refine le_trans (b := 2/(q : ℚ)*(1+(-1)*(1/(q : ℚ)))) ?_
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  apply le_of_eq
  field_simp
  ring

theorem sibling_product {q : ℕ} (d : ℕ) (T : Fin d → Tree q) (P : Fin d → FiniteLaw)
    (hq : 2 ≤ q) (h : ∀ i, SizeLaw (T i) (P i)) :
    (∏ i, (1-mean (P i) (separates q))) ≤ (1-2*((q : ℚ)-1)/(q : ℚ)^2)^d := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℚ) := by linarith
  have hp' : 0 < (q : ℚ)-1 := by linarith
  have h₀ (i : Fin d) : 0 ≤ 1-mean (P i) (separates q) := by
    apply sub_nonneg.mpr
    refine (P i).maxima fun x _ => ?_
    rw [separates, div_le_one (by positivity)]
    nlinarith [sq_nonneg ((q : ℚ) - 2*x)]
  have hp := prod_le_prod₀ (s := univ) (f := fun i => 1-mean (P i) (separates q))
    (g := fun _ => 1-2*((q : ℚ)-1)/(q : ℚ)^2) (fun i _ => h₀ i)
    (fun i _ => sub_le_sub_left (sibling_bound _ _ hq (h i)).2 1)
  simpa using hp

end SparsePPS
