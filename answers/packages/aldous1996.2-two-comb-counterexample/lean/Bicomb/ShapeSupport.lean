module

public import Bicomb.ShapeObstruction
public import Bicomb.ShapeLaw

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

/-- A labelled tree cannot be more likely than any one of its restrictions. -/
theorem mass_le_restriction {p : Law} (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    {x s : Labels} (hne : s.Nonempty) (hsub : s ⊆ x) (h : Hierarchy) :
    p x h ≤ p s (restrictTree h s) := by
  have hx := hne.mono hsub
  by_cases hb : Binary x h
  · rw [← hs x s hne hsub, mass]
    have bound := Finset.single_le_sum
      (f := fun g => @ite ℝ (restrictTree g s = restrictTree h s) (Classical.propDecidable _)
        (p x g) 0)
      (fun g _ => by split; exact (hp x hx).1 g; exact le_rfl)
      (binary_clusters hb)
    simpa only [ite_true] using bound
  · rw [(hp x hx).2.1 h hb]
    exact (hp s hne).1 _

theorem nonbicomb_le_giraffe {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) {x : Labels} {h : Hierarchy} (hb : Binary x h)
    (hn : ¬ ∃ w ∈ histories x, tree w = h) : p x h ≤ p fiveLabels giraffe := by
  obtain ⟨σ, hsub, hres⟩ := (bicomb_or_giraffe hb).resolve_left hn
  have hne : fiveLabels.Nonempty := by decide
  have bound := mass_le_restriction hp hs (hne.image σ) hsub h
  rw [hres, he fiveLabels hne giraffe σ] at bound
  exact bound

/-- A single labelled giraffe tests bicomb support at all sample sizes. -/
theorem support_iff_giraffe_zero {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) : BicombSupport p ↔ p fiveLabels giraffe = 0 := by
  constructor
  · intro hb
    exact by_contra fun hn => giraffe_not_bicomb (hb fiveLabels (by decide) giraffe hn)
  · intro hz x hx h hn
    have hb : Binary x h := by_contra fun hnb => hn ((hp x hx).2.1 h hnb)
    by_contra hno
    exact hn (le_antisymm ((nonbicomb_le_giraffe hp he hs hb hno).trans_eq hz) ((hp x hx).1 h))

end Bicomb
