import CaterpillarDistance.Defs

/-!
Concrete ranked-caterpillar chambers in the profile model.  A permutation
orders the leaf attachments; its first two leaves share the lowest clock.
The remaining n+1 entries are exactly the internal clocks.  These lemmas
supply the cover, chart containment, norms, and equal-height identifications
used with the standard subdivision invariance of polyhedral length metrics.
The latter general geometric theorem is an explicit background boundary.
-/

noncomputable section
open scoped BigOperators

namespace CaterpillarDistance

abbrev FineOrder (n : ℕ) := Equiv.Perm (Fin (n + 2))

def InFine {n : ℕ} (o : FineOrder n) (h : Profile (Fin (n + 2))) : Prop :=
  Monotone (h.height ∘ o)

def fineClocks {n : ℕ} (o : FineOrder n) (h : Profile (Fin (n + 2))) :
    Fin (n + 1) → ℝ := fun i => h.height (o i.succ)

def fineCost {n : ℕ} (o : FineOrder n) (h g : Profile (Fin (n + 2))) : ℝ :=
  ∑ i, |fineClocks o h i - fineClocks o g i|

theorem fine_first_minimum {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) : h.height (o 0) = h.base := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.cherry
  apply le_antisymm _ (h.lower _)
  have hv := ho (Fin.zero_le (o.symm a))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, ha] using hv

theorem fine_second_minimum {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    h.height (o (0 : Fin (n + 1)).succ) = h.base := by
  obtain ⟨a, b, hab, ha, hb⟩ := h.cherry
  have hne : (o.symm a).val ≠ (o.symm b).val := by
    intro heq
    apply hab
    exact o.symm.injective (Fin.ext heq)
  have hidx : (0 : Fin (n + 1)).succ ≤ o.symm a ∨
      (0 : Fin (n + 1)).succ ≤ o.symm b := by
    change 1 ≤ (o.symm a).val ∨ 1 ≤ (o.symm b).val
    omega
  apply le_antisymm _ (h.lower _)
  rcases hidx with hi | hi
  · have hv := ho hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, ha] using hv
  · have hv := ho hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, hb] using hv

/-- Every physical profile lies in a concrete weakly ordered ranked chamber. -/
theorem fine_cover {n : ℕ} (h : Profile (Fin (n + 2))) :
    ∃ o : FineOrder n, InFine o h :=
  ⟨Tuple.sort h.height, Tuple.monotone_sort h.height⟩

theorem fine_order_cherry_distinct {n : ℕ} (o : FineOrder n) :
    o 0 ≠ o (0 : Fin (n + 1)).succ := by
  intro h
  have heq := o.injective h
  have hv := congrArg Fin.val heq
  simp only [Fin.val_zero, Fin.val_succ] at hv
  omega

/-- A ranked chamber is contained in its designated coarse cherry chart. -/
theorem fine_in_cherry_chart {n : ℕ} {o : FineOrder n}
    {h : Profile (Fin (n + 2))} (ho : InFine o h) :
    InChart (o 0) (o (0 : Fin (n + 1)).succ) h :=
  ⟨fine_first_minimum ho, fine_second_minimum ho⟩

theorem fine_shared_chart {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    SharedChart h g :=
  ⟨o 0, o (0 : Fin (n + 1)).succ, fine_order_cherry_distinct o,
    fine_in_cherry_chart hh, fine_in_cherry_chart hg⟩

/-- The chart cost counts each internal clock once, including the cherry clock. -/
theorem fine_cost_eq_chartCost {n : ℕ} {o : FineOrder n}
    {h g : Profile (Fin (n + 2))} (hh : InFine o h) (hg : InFine o g) :
    fineCost o h g = chartCost h g := by
  have hsum : leafL1 h g =
      ∑ i : Fin (n + 2), |h.height (o i) - g.height (o i)| := by
    exact (Equiv.sum_comp o (fun i => |h.height i - g.height i|)).symm
  rw [chartCost, hsum, Fin.sum_univ_succ, fine_first_minimum hh,
    fine_first_minimum hg]
  unfold fineCost fineClocks
  ring

/-- Concrete convex interpolation in a fixed fine chamber. -/
def fineBlend {n : ℕ} (o : FineOrder n) (h g : Profile (Fin (n + 2)))
    (hh : InFine o h) (hg : InFine o g) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Profile (Fin (n + 2)) where
  height i := (1 - t) * h.height i + t * g.height i
  base := (1 - t) * h.base + t * g.base
  nonnegative := add_nonneg (mul_nonneg (by linarith) h.nonnegative)
    (mul_nonneg ht0 g.nonnegative)
  lower i := add_le_add
    (mul_le_mul_of_nonneg_left (h.lower i) (by linarith))
    (mul_le_mul_of_nonneg_left (g.lower i) ht0)
  cherry := by
    refine ⟨o 0, o (0 : Fin (n + 1)).succ, fine_order_cherry_distinct o, ?_, ?_⟩
    · rw [fine_first_minimum hh, fine_first_minimum hg]
    · rw [fine_second_minimum hh, fine_second_minimum hg]

theorem fineBlend_inFine {n : ℕ} (o : FineOrder n)
    (h g : Profile (Fin (n + 2))) (hh : InFine o h) (hg : InFine o g)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InFine o (fineBlend o h g hh hg t ht0 ht1) := by
  intro i j hij
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hh hij) (by linarith))
    (mul_le_mul_of_nonneg_left (hg hij) ht0)

def swapFineOrder {n : ℕ} (o : FineOrder n) (i j : Fin (n + 2)) : FineOrder n :=
  (Equiv.swap i j).trans o

/-- At an equal-height face, swapping the relevant labels changes no physical
attachment.  Adjacent swaps give the ordinary ranked-caterpillar face gluings. -/
theorem equal_height_swap {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (heq : h.height (o i) = h.height (o j)) :
    h.height ∘ swapFineOrder o i j = h.height ∘ o := by
  funext k
  by_cases hki : k = i
  · subst k
    simpa [swapFineOrder] using heq.symm
  · by_cases hkj : k = j
    · subst k
      simpa [swapFineOrder] using heq
    · simp [swapFineOrder, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem equal_height_swap_inFine {n : ℕ} (o : FineOrder n)
    (h : Profile (Fin (n + 2))) (i j : Fin (n + 2))
    (ho : InFine o h) (heq : h.height (o i) = h.height (o j)) :
    InFine (swapFineOrder o i j) h := by
  unfold InFine
  rw [equal_height_swap o h i j heq]
  exact ho

end CaterpillarDistance

end
