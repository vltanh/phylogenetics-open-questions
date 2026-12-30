import LocusSymmetry.Patterns

noncomputable section
open scoped Classical
open scoped BigOperators
namespace LocusSymmetry

theorem edgeCoord_injective (m : ℕ) : Function.Injective (@edgeCoord m) := by
  intro e f h
  have hv := congrArg (fun q : Coord (m + 2) => q.val.1.val) h
  simp only [edgeCoord] at hv
  apply Fin.ext
  omega

theorem graph_site_contrast {V : Type*} [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (v : V) (e : Fin m) (q : Coord (m + 2)) :
    siteContrast (graphData g v e) q =
      ((if v = g.left e then (1 : ℤ) else 0) -
        (if v = g.right e then 1 else 0)) * (if edgeCoord e = q then 1 else 0) := by
  by_cases hl : v = g.left e
  · have hr : v ≠ g.right e := by simpa [hl] using g.loopless e
    simp [graphData, hl, hr, g.loopless e, siteContrast_representative]
  · by_cases hr : v = g.right e
    · simp [graphData, hl, hr, (g.loopless e).symm, siteContrast_swap, siteContrast_representative, neg_ite]
    · simp [graphData, hl, hr, siteContrast_fixed]

/-- Every coordinate of the *actual randomized alignment* is computed here. -/
theorem graph_contrast_action {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (s : Signs V) (q : Coord (m + 2)) :
    dataContrast (flipData s (graphData g)) q =
      ∑ e : Fin m, if edgeCoord e = q then
        signValue (s (g.left e)) - signValue (s (g.right e)) else 0 := by
  classical
  unfold dataContrast
  simp_rw [locusContrast_action, locusContrast, graph_site_contrast, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have term (v : V) :
      signValue (s v) *
        (((if v = g.left e then (1 : ℤ) else 0) -
          (if v = g.right e then 1 else 0)) * (if edgeCoord e = q then 1 else 0)) =
      ((if v = g.left e then signValue (s v) else 0) -
        (if v = g.right e then signValue (s v) else 0)) *
          (if edgeCoord e = q then 1 else 0) := by
    split_ifs <;> ring
  simp_rw [term]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

private theorem l1_injective_embedding_dec {E J : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    (f : E → J) (hf : Function.Injective f) (a : E → ℤ) :
    (∑ j, |∑ e, if f e = j then a e else 0|) = ∑ e, |a e| := by
  classical
  have one (j : J) : |∑ e, if f e = j then a e else 0| =
      ∑ e, if f e = j then |a e| else 0 := by
    by_cases hj : ∃ e, f e = j
    · obtain ⟨e, rfl⟩ := hj
      simp [hf.eq_iff]
    · have hn (e : E) : f e ≠ j := fun h => hj ⟨e, h⟩
      simp [hn]
  simp_rw [one]
  rw [Finset.sum_comm]
  simp

theorem l1_injective_embedding {E J : Type*} [Fintype E] [Fintype J]
    (f : E → J) (hf : Function.Injective f) (a : E → ℤ) :
    (∑ j, |∑ e, if f e = j then a e else 0|) = ∑ e, |a e| := by
  exact l1_injective_embedding_dec f hf a

theorem sign_difference (a b : Bool) :
    |signValue a - signValue b| = if a ≠ b then (2 : ℤ) else 0 := by
  cases a <;> cases b <;> norm_num [signValue]

/-- The raw statistic equals twice the cut size. -/
theorem graph_score_cut {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (s : Signs V) :
    rawScore (flipData s (graphData g)) = 2 * (cutSize g s : ℤ) := by
  classical
  unfold rawScore
  simp_rw [graph_contrast_action]
  have hsum := l1_injective_embedding_dec edgeCoord (edgeCoord_injective m)
    (fun e => signValue (s (g.left e)) - signValue (s (g.right e)))
  rw [hsum]
  simp_rw [sign_difference]
  have h (e : Fin m) :
      (if s (g.left e) ≠ s (g.right e) then (2 : ℤ) else 0) =
      2 * (if s (g.left e) ≠ s (g.right e) then (1 : ℤ) else 0) := by
    split_ifs <;> norm_num
  simp_rw [h]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_boole, cutSize]

/-- Explicit witness-preserving MAX-CUT reduction to conditional tail attainability. -/
theorem graph_threshold_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (g : EdgeData V (Fin m)) (K : ℕ) :
    (∃ s : Signs V, 2 * (K : ℤ) ≤ rawScore (flipData s (graphData g))) ↔
      ∃ s : Signs V, K ≤ cutSize g s := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [graph_score_cut] at hs
    have h : (K : ℤ) ≤ cutSize g s := by omega
    exact_mod_cast h
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [graph_score_cut]
    exact_mod_cast Nat.mul_le_mul_left 2 hs

end LocusSymmetry
