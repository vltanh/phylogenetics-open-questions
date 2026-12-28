module
public import RelativeBlocks.QuartetDefs
public import RelativeBlocks.Tree

@[expose] public noncomputable section
open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter
namespace RelativeBlocksProof

private lemma gap_of_display {I E : Type*} (S : Finset E) (C : E → I → Bool) (w : E → ℝ)
    (o : I) (ht : Resolved S C o) (r : ℝ) (hr : 0 < r) (hw : ∀ e ∈ S, r ≤ w e)
    (x y z : I) (h : displays S C x y z) :
    2*r ≤ splitMetric S C w (x,z) + splitMetric S C w (y,o) -
      (splitMetric S C w (x,y) + splitMetric S C w (z,o)) := by
  classical
  obtain ⟨e, he, hx, hy, hz⟩ := h
  simp only [splitMetric, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum (f := fun f =>
    splitCost (C f) (w f) x z + splitCost (C f) (w f) y o -
    (splitCost (C f) (w f) x y + splitCost (C f) (w f) z o)) ?_ he)
  · simp [splitCost,hx,hy,hz,ht.outside e he]
    linarith [hw e he]
  · intro f hf
    have h₁ := ht.laminar e he f hf x y z hx hy hz
    have h₂ := ht.laminar e he f hf y x z hy hx hz
    have h₃ := hw f hf
    cases hfx : C f x <;> cases hfy : C f y <;> cases hfz : C f z <;>
      simp [splitCost, ht.outside f hf, hfx, hfy, hfz] at h₁ h₂ ⊢
    linarith

private lemma symmetric_split {I E : Type*} (S : Finset E) (C : E → I → Bool) (w : E → ℝ)
    (x y : I) : splitMetric S C w (x,y) = splitMetric S C w (y,x) := by
  simp only [splitMetric,splitCost]
  simp_rw [eq_comm (a := C _ x) (b := C _ y)]

/-- `thm:tree` Error below half the minimum edge length preserves every rooted triple. -/
theorem triples_radius {I E : Type*} (S : Finset E) (C : E → I → Bool) (w : E → ℝ)
    (o : I) (ht : Resolved S C o) (r : ℝ) (hr : 0 < r) (hw : ∀ e ∈ S, r ≤ w e)
    (d : I × I → ℝ) (hd : ∀ p, |d p - splitMetric S C w p| < r/2) :
    readTriples o d = rootedTriples S C o := by
  funext x y z
  apply propext
  simp only [readTriples, rootedTriples]
  have a := abs_lt.mp (hd (x,y))
  have b := abs_lt.mp (hd (x,z))
  have c := abs_lt.mp (hd (y,z))
  have a' := abs_lt.mp (hd (z,o))
  have b' := abs_lt.mp (hd (y,o))
  have c' := abs_lt.mp (hd (x,o))
  have gap := gap_of_display S C w o ht r hr hw
  have symm := symmetric_split S C w x y
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨ha, ?_⟩
    rcases ht.binary x y z ha with h | h | h
    · exact h
    · linarith [gap x z y h]
    · linarith [gap y z x h]
  · rintro ⟨ha,h⟩
    have h' : displays S C y x z := by
      obtain ⟨e, he, hx, hy, hz⟩ := h
      exact ⟨e, he, hy, hx, hz⟩
    exact ⟨ha, by linarith [gap x y z h], by linarith [gap y x z h']⟩

/-- `thm:tree` The direct rooted-triple procedure recovers the split metric's topology in probability. -/
theorem triples_consistency {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I E : Type*} [Fintype I] [Nonempty I]
    (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i))
    (left right : I × I → List Branch) (m : I × I → ℝ) (hm : ∀ j, 0 < m j)
    (hu : ∀ j, a j.1 = m j * growth (left j))
    (hv : ∀ j, a j.2 = m j * growth (right j))
    (h : ∀ j, pairLaw μ (family (P j.1) (Y j.1)) (family (P j.2) (Y j.2))
      (a j.1) (a j.2) (m j * signal (left j) * signal (right j)))
    (S : Finset E) (C : E → I → Bool) (w : E → ℝ) (o : I) (ht : Resolved S C o)
    (r : ℝ) (hr : 0 < r) (hw : ∀ e ∈ S, r ≤ w e)
    (hd : ∀ j, pathLength (left j ++ right j) = splitMetric S C w j) :
    Tendsto (fun k => μ.real {w | readTriples o (fun j : I × I =>
      inferred (minLeaf P) (P j.1) (P j.2) (Y j.1) (Y j.2) k w) ≠ rootedTriples S C o})
      atTop (𝓝 0) := by
  refine tree_recovery P Y a ha hp hx Prod.fst Prod.snd left right m hm hu hv h
    (readTriples o) (rootedTriples S C o) r hr ?_
  intro x hclose
  exact triples_radius S C w o ht r hr hw x (fun p => by rw [← hd p]; exact hclose p)

end RelativeBlocksProof
