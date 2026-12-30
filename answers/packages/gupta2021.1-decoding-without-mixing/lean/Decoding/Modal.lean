module
public import Decoding.Empirical

@[expose] public noncomputable section

namespace Decoding

variable {X : Type} [DecidableEq X] {n : ℕ} {rows : Rows X n}
  {A B : Alignment X} {samples : List (Alignment X)}

private lemma foldBound {Y : Type} (f : Y → ℝ) (l : List Y) (b : ℝ) :
    b ≤ l.foldl (fun a y => max a (f y)) b ∧
    ∀ y ∈ l, f y ≤ l.foldl (fun a y => max a (f y)) b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    obtain ⟨u,v⟩ := ih (max b (f a))
    refine ⟨(le_max_left _ _).trans u, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (le_max_right _ _).trans u
    · exact v y hy

private lemma bestBound (good : ∀ s ∈ samples, WellFormed rows s)
    (ha : WellFormed rows A) (x : X) :
    frequency samples (columnAt A x) ≤
      samples.foldl (fun a y => max a (frequency samples (columnAt y x))) 0 := by
  obtain ⟨u,v⟩ := foldBound (fun a => frequency samples (columnAt a x)) samples 0
  by_cases h : ∃ s ∈ samples, columnAt A x ∈ s
  · obtain ⟨s,hs,hx⟩ := h
    simpa only [(atIff (good s hs) ha x).mp hx] using v s hs
  · have e : (samples.filter fun a => decide (columnAt A x ∈ a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs he
      exact h ⟨s,hs,of_decide_eq_true he⟩
    simpa [frequency, e] using u

/-- A residue with a high reference frequency can disagree only at the
cost of the corresponding score deficit. -/
theorem modalCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ} {rows : Rows X n}
    {samples : List (Alignment X)} {A B : Alignment X}
    (good : ∀ s ∈ samples, WellFormed rows s)
    (ha : WellFormed rows A) (hb : WellFormed rows B) (γ : ℝ) (positive : 0 < γ) :
    (mismatch A B : ℝ) ≤ (unsupported samples B γ : ℝ) + modalGap samples A / (2*γ) := by
  classical
  let best := fun x => samples.foldl (fun a y => max a (frequency samples (columnAt y x))) 0
  have bound (x : X) :
      (if columnAt A x ≠ columnAt B x then (1 : ℝ) else 0) ≤
      (if frequency samples (columnAt B x) < 1/2 + γ then (1 : ℝ) else 0) +
      (best x - frequency samples (columnAt A x)) / (2*γ) := by
    have h1 : frequency samples (columnAt A x) ≤ best x := bestBound good ha x
    have h2 : frequency samples (columnAt B x) ≤ best x := bestBound good hb x
    have h3 := div_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ 2*γ)
    split
    next h =>
      split
      next => linarith
      next h4 =>
        rw [zero_add, le_div_iff₀ (by positivity)]
        linarith [freqDisjoint good ha hb h]
    next => split <;> linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← scoreAt ha] at h
  exact h

end Decoding
