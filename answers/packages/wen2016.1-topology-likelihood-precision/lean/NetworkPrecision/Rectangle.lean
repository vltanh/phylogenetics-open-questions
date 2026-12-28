module

public import NetworkPrecision.Traverse
public import NetworkPrecision.Emission

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X]  {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

abbrev intervalLaw : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure intervalLaw where
  measure_univ := by simp [intervalLaw, Real.volume_Ico]

instance (n k : ℕ) : IsProbabilityMeasure (noiseLaw n k) := by
  unfold noiseLaw
  infer_instance

lemma ae_proper (n k : ℕ) : ∀ᵐ u ∂noiseLaw n k, proper u := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : DrawIndex n k => intervalLaw) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ico)

lemma less_cut {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : intervalLaw.real (Set.Iio a) = a := by
  have e : Set.Iio a ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun q => ⟨q.2.1,q.1⟩, fun q => ⟨q.2,q.1,q.2.trans_le h.2⟩⟩
  rw [measureReal_def, intervalLaw, Measure.restrict_apply measurableSet_Iio, e,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal h.1]

lemma ge_cut {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : intervalLaw.real (Set.Ici a) = 1-a := by
  have e : Set.Ici a ∩ Set.Ico (0 : ℝ) 1 = Set.Ico a 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
    exact ⟨fun q => ⟨q.1,q.2.2⟩, fun q => ⟨q.1,h.1.trans q.1,q.2⟩⟩
  rw [measureReal_def, intervalLaw, Measure.restrict_apply measurableSet_Ici, e,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h.2)]

abbrev Site (N : BinaryNetwork n X) := Edge N ⊕ Reticulation N

def loc (N : BinaryNetwork n X) : Site N → DrawIndex n (Fintype.card X)
  | .inl e => (0,e.val.1,e.val.2,0)
  | .inr h => (2,h.val,h.val,0)

lemma loc_injective (N : BinaryNetwork n X) : Function.Injective (loc N) := by
  rintro (e|i) (f|j) h <;> simp [loc] at h ⊢
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact Subtype.ext h

def readSite (N : BinaryNetwork n X) (u : Noise n (Fintype.card X)) (i : Site N) : ℝ :=
  u (loc N i)

lemma site_law (N : BinaryNetwork n X) :
    MeasurePreserving (readSite N) (noiseLaw n (Fintype.card X))
      (Measure.pi (fun _ : Site N => intervalLaw)) := by
  have e := measurePreserving_eval (fun _ : DrawIndex n (Fintype.card X) => intervalLaw)
  refine ⟨Measurable.of_eval fun i => (e (loc N i)).measurable, ?_⟩
  have ind : iIndepFun (fun i => Function.eval (loc N i)) (noiseLaw n (Fintype.card X)) :=
    (iIndepFun_pi (μ := fun _ : DrawIndex n (Fintype.card X) => intervalLaw)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)).precomp (loc_injective N)
  exact (ind.map_fun_eq_pi_map fun i => (e (loc N i)).measurable.aemeasurable).trans
    (congrArg Measure.pi (funext fun i => (e (loc N i)).map_eq))

def box (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (b : Reticulation N → Bool) : Site N → Set ℝ
  | .inl e => if active N e.val.1 then Set.Iio (1-Real.exp (-t e.val.1 e.val.2)) else Set.univ
  | .inr h => if b h then Set.Iio (γ h.val) else Set.Ici (γ h.val)

omit [Fintype X] in
lemma box_measurable (i : Site N) : MeasurableSet (box N t γ b i) := by
  cases i <;> simp only [box] <;> split <;> measurability

def good (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) (γ : Vertex n → ℝ)
    (b : Reticulation N → Bool) := readSite N ⁻¹' Set.univ.pi (box N t γ b)

lemma measurable_good : MeasurableSet (good N t γ b) :=
  (site_law N).measurable (MeasurableSet.univ_pi box_measurable)

lemma mem_good : u ∈ good N t γ b ↔ clocks N t u ∧ choices N γ u b := by
  change (∀ i ∈ Set.univ, readSite N u i ∈ box N t γ b i) ↔ _
  constructor
  · intro h
    constructor
    · intro v p e a
      simpa [readSite, loc, box, a] using h (.inl ⟨(v,p),e⟩) trivial
    · intro i
      cases y : b i <;> simpa [readSite, loc, box, y] using h (.inr i) trivial
  · rintro ⟨h,j⟩ (e|i) -
    · by_cases a : active N e.val.1
      · simpa [readSite, loc, box, a] using h _ _ e.property a
      · simp [box, a]
    · cases y : b i <;> simpa [readSite, loc, box, y] using j i

lemma good_mass (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) (hg : legal γ) :
    (noiseLaw n (Fintype.card X)).real (good N t γ b) = protectedMass N t * weight N γ b := by
  rw [measureReal_def, good, (site_law N).measure_preimage
    (MeasurableSet.univ_pi box_measurable).nullMeasurableSet, Measure.pi_pi,
    ENNReal.toReal_prod, Fintype.prod_sum_type]
  congr 1
  · unfold protectedMass
    refine prod_congr rfl fun e _ => ?_
    simp only [box]
    split
    · exact less_cut ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht e))),
        sub_le_self _ (Real.exp_pos _).le⟩
    · simp
  · unfold weight
    refine prod_congr rfl fun h _ => ?_
    simp only [box]
    split
    · exact less_cut (hg h.val)
    · exact ge_cut (hg h.val)

lemma disjoint_good : Pairwise (Function.onFun Disjoint (good N t γ)) := by
  intro a b h
  apply Set.disjoint_left.mpr
  intro u j k
  exact h (funext fun i => Bool.eq_iff_iff.mpr
    (((mem_good.mp j).2 i).trans ((mem_good.mp k).2 i).symm))

omit [Fintype X] in
lemma weights_one (N : BinaryNetwork n X) (γ : Vertex n → ℝ) :
    ∑ b : Reticulation N → Bool, weight N γ b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (i : Reticulation N) (b : Bool) =>
    if b then γ i.val else 1 - γ i.val)]
  simp

end
end NetworkPrecision
