module

public import NNISPRGap.Samples
public import NNISPRGap.Separation
public import NNISPRGap.Uniform
public import NNISPRGap.Concentration

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem both_weights {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n)
    (hs : q.s = Real.exp (-q.L)) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (hN : abundant q N) {μ : Ω → Measure (E → ℝ)}
    (hμ : ∀ x (d : Fin N → X), covered q (G.F x) d (integrated (G.F x) d (μ x))) :
    failure G q.L μ N ≤ failureBound q N := by
  have hp := mixture_centered q G.edges ht G.S G.U G.labels
  rw [failure, ← hs]
  refine le_trans ?_ (good_sample q G.classes hN hp)
  apply chance_mono (iid_pmf hp.1 N)
  intro d hfail hd
  apply hfail
  rw [fitting, ← hs]
  exact ⟨mixing_separation G q hN hd (fun x ↦ profile_covered q (G.F x) d),
    mixing_separation G q hN hd (fun x ↦ hμ x d)⟩

end NNISPRGap
