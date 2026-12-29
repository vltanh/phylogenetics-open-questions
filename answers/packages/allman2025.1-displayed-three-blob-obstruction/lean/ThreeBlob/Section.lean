module

public import ThreeBlob.Support

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

open MeasureTheory

/-- `lem:section` Finitely many zeros on each parallel line give a null set. -/
theorem section_null {α : Type*} [Fintype α] (f : (α → ℝ) → ℝ) (hf : Continuous f)
    (d : α → ℝ) (hp : ∀ x : α → ℝ, {t : ℝ | f (x + t • d) = 0}.Finite) :
    ∀ᵐ x, f x ≠ 0 := by
  let D := α → ℝ
  let μ : Measure D := volume
  let ν : Measure ℝ := volume
  let Q (z : ℝ × D) := f (z.2 + z.1 • d) ≠ 0
  have hq : MeasurableSet {z | Q z} := by
    apply IsOpen.measurableSet
    exact isOpen_ne_fun (hf.comp (continuous_snd.add (continuous_fst.smul continuous_const)))
      continuous_const
  have h : ∀ᵐ z ∂μ.prod ν, Q (Prod.swap z) := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_swap hq)).mpr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [ae_iff]
    simpa [Q] using (hp x).measure_zero ν
  have h' : ∀ᵐ z ∂ν.prod μ, Q z := by
    rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hq]
    exact h
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod h').exists
  rw [ae_iff, ← measure_preimage_add_right (volume : Measure (α → ℝ)) (t • d)]
  exact ae_iff.mp ht

variable [Fintype E] {e : E}

theorem continuous_length (N : Network V E) (b : E → ℝ) (s : V → Bool) (i : Port) :
    Continuous fun l : N.Free => N.Length (N.metric b l) s i := by
  unfold Length
  apply continuous_finsetSum
  intro e _
  simp only [metric]
  by_cases he : N.TreeArc e
  · simpa [he] using (continuous_apply (⟨e,he⟩ : {e // N.TreeArc e}) (A := fun _ => ℝ))
  simp [he,continuous_const]

/-- `lem:section` Changing one tree length varies precisely the arms containing that arc. -/
theorem move_length (N : Network V E) (b : E → ℝ) (he : N.TreeArc e) (s : V → Bool)
    (i : Port) (l : N.Free) (t : ℝ) :
    N.Length (N.metric b (l + t • Pi.single ⟨e,he⟩ (1 : ℝ))) s i =
      N.Length (N.metric b l) s i + t * N.indicator i s e := by
  have h (a : E) :
      N.metric b (l + t • Pi.single ⟨e,he⟩ (1 : ℝ)) a =
        N.metric b l a + if a = e then t else 0 := by
    by_cases ha : a = e
    · subst a
      simp [metric,he]
    by_cases hu : N.TreeArc a
    · have hn : (⟨a,hu⟩ : {e // N.TreeArc e}) ≠ ⟨e,he⟩ := fun h => ha (congrArg Subtype.val h)
      simp [metric, hu,ha,hn]
    simp [metric,hu,ha]
  simp only [Length,h,sum_add_distrib]
  rw [sum_ite_eq' _ e (fun _ => t)]
  simp [ArmEdges,indicator]

end Network

end ThreeBlob
