module

public import DisplayedAssignment.GlobalDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

variable {I D : Type} [Fintype I] {H : D → Type}
    [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]

omit [Fintype I] in
private lemma realization (fit : I → (d : D) → H d → ℝ) (d : D) :
    ∃ s : I → H d, ∀ i, fit i d (s i) = locusFit fit i d := by
  have h (i : I) : ∃ t : H d, fit i d t = locusFit fit i d := by
    obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (fit i d)
    exact ⟨x, hx.symm⟩
  exact Classical.axiomOfChoice h

private lemma bound (fit : I → (d : D) → H d → ℝ) (d : D) (s : I → H d) :
    ∑ i, fit i d (s i) ≤ orientationFit fit d :=
  sum_le_sum fun i _ => le_sup' (fit i d) (mem_univ _)

theorem global_iff {I D : Type} [Fintype I] {H : D → Type} [∀ d, Fintype (H d)]
    [∀ d, Nonempty (H d)] (fit : I → (d : D) → H d → ℝ) (d : D) (s : I → H d) :
    GlobalBest fit d s ↔ (∀ e, orientationFit fit e ≤ orientationFit fit d) ∧
        ∀ i, fit i d (s i) = locusFit fit i d := by
  have hb (e : D) (t : I → H e) := bound fit e t
  have he : ∑ i, fit i d (s i) = orientationFit fit d ↔
      ∀ i, fit i d (s i) = locusFit fit i d := by
    unfold orientationFit
    rw [sum_eq_sum_iff_of_le (fun i _ => show fit i d (s i) ≤ locusFit fit i d from
      le_sup' (fit i d) (mem_univ _))]
    simp only [mem_univ, forall_true_left]
  rw [← he]
  constructor
  · intro hm
    have hmax (e : D) : orientationFit fit e ≤ ∑ i, fit i d (s i) := by
      obtain ⟨t, ht⟩ := realization fit e
      simpa only [ht, orientationFit] using hm e t
    exact ⟨fun e => (hmax e).trans (hb d s), le_antisymm (hb d s) (hmax d)⟩
  · rintro ⟨hm, hs⟩ e t
    rw [hs]
    exact (hb e t).trans (hm e)

theorem global_exists {I D : Type} [Fintype I] [Fintype D] [Nonempty D]
    {H : D → Type} [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]
    (fit : I → (d : D) → H d → ℝ) : ∃ d, ∃ s : I → H d, GlobalBest fit d s := by
  obtain ⟨d, _, hd⟩ := exists_max_image univ (orientationFit fit) univ_nonempty
  obtain ⟨s, hs⟩ := realization fit d
  exact ⟨d, s, (global_iff fit d s).mpr ⟨fun e => hd e (mem_univ _), hs⟩⟩

theorem local_regret {Q Z : Type} [Fintype Q] (exactLoss approxLoss : Q → Z → ℝ)
    (ε : Q → ℝ) (herror : ∀ q z, |approxLoss q z - exactLoss q z| ≤ ε q)
    (z y : Z) (hmin : ∑ q, approxLoss q z ≤ ∑ q, approxLoss q y) :
    ∑ q, exactLoss q z ≤ ∑ q, exactLoss q y + 2 * ∑ q, ε q := by
  have hz : ∑ q, exactLoss q z ≤ ∑ q, approxLoss q z + ∑ q, ε q := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    linarith [(abs_le.mp (herror q z)).1]
  have hy : ∑ q, approxLoss q y ≤ ∑ q, exactLoss q y + ∑ q, ε q := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    linarith [(abs_le.mp (herror q y)).2]
  linarith

end DisplayedAssignment
