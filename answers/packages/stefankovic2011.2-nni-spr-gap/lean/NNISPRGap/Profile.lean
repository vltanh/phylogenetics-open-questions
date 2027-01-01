module

public import NNISPRGap.Model
public import NNISPRGap.Product

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem likelihood_continuous {E X : Type} [Fintype E] {N : ℕ}
    (f : Report E X) (d : Fin N → X) : Continuous (likelihood f d) := by
  unfold likelihood site
  refine continuous_finsetProd _ fun j _ => ?_
  simp_rw [← Finset.sum_filter]
  refine continuous_finsetSum _ fun z _ => ?_
  unfold massAt
  refine continuous_finsetProd _ fun e _ => ?_
  by_cases he : z e = 0 <;> simp [change, he] <;> fun_prop

theorem likelihood_range {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {a : E → ℝ} (ha : legal a) :
    likelihood f d a ∈ Set.Icc (0:ℝ) 1 := by
  have hp := site_law ha f
  have hnonneg (j : Fin N) (_ : j ∈ Finset.univ) := hp.1 (d j)
  refine ⟨Finset.prod_nonneg hnonneg, Finset.prod_le_one₀ hnonneg ?_⟩
  intro j _
  exact (Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ (d j))).trans_eq hp.2

theorem profile_max {E X : Type} [Fintype E] {N : ℕ}
    (f : Report E X) (d : Fin N → X) :
    (∃ a, legal a ∧ likelihood f d a = peak f d) ∧
      ∀ a, legal a → likelihood f d a ≤ peak f d := by
  have hc : IsCompact {a : E → ℝ | legal a} := by
    simpa [Set.pi, legal] using
      isCompact_univ_pi (s := fun _ : E => Set.Icc (0:ℝ) (3/4)) (fun _ => isCompact_Icc)
  have hne : {a : E → ℝ | legal a}.Nonempty := ⟨0, fun _ => by norm_num⟩
  have himage := hc.image (likelihood_continuous f d)
  exact ⟨himage.sSup_mem (hne.image _), fun a ha => le_csSup himage.bddAbove ⟨a, ha, rfl⟩⟩

theorem compare_fit {E X : Type} [Fintype E] {N : ℕ} {a b : E → ℝ} (ha : legal a)
    (f : Report E X) (d : Fin N → X) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ e c, r * change (a e) c ≤ change (b e) c) :
    r ^ (Fintype.card E * N) * likelihood f d a ≤ likelihood f d b := by
  have hsite (j : Fin N) : 0 ≤ site f a (d j) :=
    Finset.sum_nonneg fun z _ => ite_nonneg ((assignment_law ha).1 z) le_rfl
  have hprod : (∏ j, r ^ Fintype.card E * site f a (d j)) ≤ likelihood f d b :=
    Finset.prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg hr _) (hsite j))
      (fun j _ => compare_site ha f (d j) hr h)
  simpa only [likelihood, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul] using hprod

end NNISPRGap
