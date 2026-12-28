module

public import BiconvexInput.Defs

@[expose] public section

namespace BiconvexInput

open scoped BigOperators
open QueryTree

/-- Agreement on the literal adaptive execution path fixes both answer and path. -/
theorem transcript_stability {Cell Out : Type*} (D : QueryTree Cell Out)
    (f g : Cell → Bool) :
    (∀ c ∈ D.transcript f, f c = g c) →
      D.eval f = D.eval g ∧ D.transcript f = D.transcript g := by
  induction D with
  | done a => intro _; simp [eval, transcript]
  | ask c zero one ih₀ ih₁ =>
    intro h
    have hc : f c = g c := h c (by simp [transcript])
    cases hf : f c with
    | false =>
      have hg : g c = false := hc.symm.trans hf
      have ht : ∀ d ∈ zero.transcript f, f d = g d := by
        intro d hd
        exact h d (by simp [transcript, hf, hd])
      obtain ⟨he, hq⟩ := ih₀ ht
      simpa [eval, transcript, hf, hg] using And.intro he (congrArg (List.cons c) hq)
    | true =>
      have hg : g c = true := hc.symm.trans hf
      have ht : ∀ d ∈ one.transcript f, f d = g d := by
        intro d hd
        exact h d (by simp [transcript, hf, hd])
      obtain ⟨he, hq⟩ := ih₁ ht
      simpa [eval, transcript, hf, hg] using And.intro he (congrArg (List.cons c) hq)

theorem eval_eq_of_unqueried {Cell I Out : Type*} (D : QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hchange : OneChange base changed cell) (i : I)
    (hmiss : cell i ∉ D.transcript base) : D.eval base = D.eval (changed i) := by
  apply (transcript_stability D base (changed i) _).1
  intro c hc
  apply (hchange i c _).symm
  intro he
  exact hmiss (he ▸ hc)

/-- Deterministic query obstruction for any injectively indexed one-entry family. -/
theorem deterministic_query_bound {Cell I Out : Type*} [Fintype I] [DecidableEq Cell]
    (D : QueryTree Cell Out) (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) (hinj : Function.Injective cell)
    (hchange : OneChange base changed cell)
    (hdiff : ∀ i, D.eval base ≠ D.eval (changed i)) :
    Fintype.card I ≤ (D.transcript base).length := by
  classical
  have hsub : Finset.univ.image cell ⊆ (D.transcript base).toFinset := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    apply List.mem_toFinset.mpr
    by_contra hm
    exact hdiff i (eval_eq_of_unqueried D base changed cell hchange i hm)
  calc
    Fintype.card I = (Finset.univ.image cell).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (D.transcript base).toFinset.card := Finset.card_le_card hsub
    _ ≤ (D.transcript base).length := List.toFinset_card_le _

private theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  classical
  unfold bit
  split_ifs <;> norm_num

private theorem indicator_coupling {Cell I Out : Type*}
    (D : QueryTree Cell Out) (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) (hchange : OneChange base changed cell)
    (answer₀ : Out) (answer : I → Out) (hdiff : ∀ i, answer₀ ≠ answer i) (i : I) :
    1 ≤ bit (cell i ∈ D.transcript base) + bit (D.eval base ≠ answer₀) +
      bit (D.eval (changed i) ≠ answer i) := by
  classical
  by_cases hq : cell i ∈ D.transcript base
  · have h₀ := bit_nonneg (D.eval base ≠ answer₀)
    have h₁ := bit_nonneg (D.eval (changed i) ≠ answer i)
    simp only [bit, ite_eq_left hq]
    simpa only [bit] using (show (1 : ℝ) ≤ 1 + bit (D.eval base ≠ answer₀) +
      bit (D.eval (changed i) ≠ answer i) by linarith)
  by_cases he₀ : D.eval base ≠ answer₀
  · have h₁ := bit_nonneg (D.eval (changed i) ≠ answer i)
    simp only [bit, ite_eq_right hq, ite_eq_left he₀, zero_add]
    simpa only [bit] using (show (1 : ℝ) ≤ 1 + bit (D.eval (changed i) ≠ answer i) by
      linarith)
  by_cases he₁ : D.eval (changed i) ≠ answer i
  · simp [bit, hq, he₀, he₁]
  exfalso
  apply hdiff i
  exact (not_not.mp he₀).symm.trans
    ((eval_eq_of_unqueried D base changed cell hchange i hq).trans (not_not.mp he₁))

private theorem hit_sum_le_length {Cell I : Type*} [Fintype I] [DecidableEq Cell]
    (cell : I → Cell) (hinj : Function.Injective cell) (qs : List Cell) :
    (∑ i, bit (cell i ∈ qs)) ≤ (qs.length : ℝ) := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => cell i ∈ qs)
  have hs : S.image cell ⊆ qs.toFinset := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have hn : S.card ≤ qs.length := by
    calc
      S.card = (S.image cell).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ qs.toFinset.card := Finset.card_le_card hs
      _ ≤ qs.length := List.toFinset_card_le _
  have hsum : (∑ i, bit (cell i ∈ qs)) = (S.card : ℝ) := by
    have hbit (i : I) : bit (cell i ∈ qs) = if cell i ∈ qs then (1 : ℝ) else 0 := by
      by_cases hi : cell i ∈ qs <;> simp [bit, hi]
    simp_rw [hbit]
    simpa only [S] using
      (Finset.sum_boole (R := ℝ) (fun i : I => cell i ∈ qs) Finset.univ)
  rw [hsum]
  exact_mod_cast hn

/-- Finite randomized algorithms need at least `(1-2ε)|I|` expected queries on
the baseline input. Seeds may have arbitrary nonnegative real weights. -/
theorem randomized_query_bound {Seed Cell I Out : Type*}
    [Fintype Seed] [Fintype I] [DecidableEq Cell]
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hinj : Function.Injective cell) (hchange : OneChange base changed cell)
    (answer₀ : Out) (answer : I → Out) (hdiff : ∀ i, answer₀ ≠ answer i)
    (ε : ℝ) (h₀ : error weight algorithm base answer₀ ≤ ε)
    (h₁ : ∀ i, error weight algorithm (changed i) (answer i) ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight algorithm base := by
  classical
  have hi : ∀ i, 1-2*ε ≤
      expectation weight (fun s => bit (cell i ∈ (algorithm s).transcript base)) := by
    intro i
    have hc := Finset.sum_le_sum (s := (Finset.univ : Finset Seed))
      (g := fun s => weight s * (bit (cell i ∈ (algorithm s).transcript base) +
        bit ((algorithm s).eval base ≠ answer₀) +
        bit ((algorithm s).eval (changed i) ≠ answer i)))
      (fun s _ => mul_le_mul_of_nonneg_left
        (indicator_coupling (algorithm s) base changed cell hchange answer₀ answer hdiff i) (hw s))
    simp_rw [mul_add] at hc
    simp only [mul_one, Finset.sum_add_distrib, hsum] at hc
    have he₀ := h₀
    have he₁ := h₁ i
    unfold error expectation at he₀ he₁
    unfold expectation
    linarith
  calc
    (1-2*ε) * (Fintype.card I : ℝ) = ∑ i : I, (1-2*ε) := by
      simp [mul_comm]
      ring
    _ ≤ ∑ i : I, expectation weight
        (fun s => bit (cell i ∈ (algorithm s).transcript base)) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = expectation weight (fun s => ∑ i : I,
        bit (cell i ∈ (algorithm s).transcript base)) := by
      unfold expectation
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ expectedQueries weight algorithm base := by
      simp only [expectedQueries, expectation]
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (hit_sum_le_length cell hinj _) (hw s)

end BiconvexInput
