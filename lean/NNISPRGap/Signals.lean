module

public import NNISPRGap.Generator
public import NNISPRGap.Agreement

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

open scoped Classical

private theorem few_flips {E : Type} [Fintype E] {z : E → Letter} (hz : (flips z).card < 2) :
    z = 0 ∨ ∃ e, flips z = {e} := by
  by_cases h : (flips z).card = 0
  · left
    funext e
    change z e = 0
    by_contra hne
    have he : e ∈ flips z := mem_filter.mpr ⟨mem_univ _, hne⟩
    rw [card_eq_zero.mp h] at he
    exact notMem_empty _ he
  · exact Or.inr (card_eq_one.mp (by omega))

private theorem class_agreement {E X R : Type} [Fintype E] {D : Classes X R}
    (S : Component E D) (i : R) {z : E → Letter} (hz : (flips z).card < 2) :
    D.A i (S.f z) ↔ ∃ e, S.label e = i ∧ z e ≠ 0 := by
  rcases few_flips hz with rfl | ⟨e, he⟩
  · simp [S.constant, D.excl]
  · have h := S.single z e he
    constructor
    · intro hi
      have he' : e ∈ flips z := by simp [he]
      exact ⟨e, D.disj _ _ _ h hi, (mem_filter.mp he').2⟩
    · rintro ⟨j, rfl, hj⟩
      have hj' : j ∈ flips z := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [he, mem_singleton] at hj'
      subst j
      exact h

theorem component_signals {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (S : Component E D) :
    (∀ i, |chance (site S.f (edgeLaw S q.s)) (D.A i) - q.s * intensity S i| ≤ 3*q.H^2) ∧
    chance (site S.f (edgeLaw S q.s)) (other D) ≤ q.H^2 := by
  obtain ⟨ha, htot, herr⟩ := edge_errors q hm S
  have hsq : total (edgeLaw S q.s) ^ 2 ≤ q.H ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun e _ => (ha e).1) htot _
  have hempty (A : X → Prop) (h : ∀ z, (flips z).card < 2 → ¬ A (S.f z)) :
      |chance (site S.f (edgeLaw S q.s)) A| ≤ q.H ^ 2 := by
    have hp := probability_error ha S.f A (fun _ => False)
      (fun z hz => iff_false_intro (h z hz))
    have he : chance (massAt (edgeLaw S q.s)) (fun _ => False) = 0 := by simp [chance]
    rw [he, sub_zero] at hp
    exact hp.trans hsq
  constructor
  · intro i
    by_cases hi : ∃ e, S.label e = i
    · let e := hi.choose
      have he : S.label e = i := hi.choose_spec
      have hagree (z : E → Letter) (hz : (flips z).card < 2) :
          D.A i (S.f z) ↔ z e ≠ 0 := by
        rw [class_agreement S i hz]
        refine ⟨?_, fun h => ⟨e, he, h⟩⟩
        rintro ⟨j, hj, h⟩
        exact S.distinct (hj.trans he.symm) ▸ h
      have hp := probability_error ha S.f (D.A i) (fun z => z e ≠ 0) hagree
      rw [edge_chance ha e] at hp
      have hu : intensity S i = S.coeff e := by rw [intensity, dite_eq_left hi]
      rw [hu]
      refine (abs_sub_le _ (edgeLaw S q.s e) _).trans ?_
      linarith only [hp, hsq, herr e]
    · rw [intensity, dite_eq_right hi, mul_zero, sub_zero]
      refine (hempty (D.A i) ?_).trans (by linarith only [sq_nonneg q.H])
      intro z hz h
      obtain ⟨e, he, _⟩ := (class_agreement S i hz).mp h
      exact hi ⟨e, he⟩
  · refine (le_abs_self _).trans (hempty (other D) ?_)
    intro z hz h
    rcases few_flips hz with rfl | ⟨e, he⟩
    · exact h.1 S.constant
    · exact h.2 _ (S.single z e he)

end NNISPRGap
