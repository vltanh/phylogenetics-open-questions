module

public import LocusQuartets.Experiment

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Root

/-- A finite mixture interpreted as a positive measure on score differences. -/
def FiniteLaw (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ ν : Measure ℝ, ∀ f : ℝ → ℝ, Integrable f ν ∧ (∫ x, f x ∂ν) = L f

namespace FiniteLaw

variable {F G : (ℝ → ℝ) → ℝ}

theorem zero : FiniteLaw (fun _ => 0) := ⟨0, fun _ => by simp⟩

theorem point (x : ℝ) : FiniteLaw (fun f => f x) :=
  ⟨Measure.dirac x, fun f => ⟨integrable_dirac (by finiteness), integral_dirac f x⟩⟩

theorem add (h : FiniteLaw F) (g : FiniteLaw G) : FiniteLaw (fun f => F f + G f) := by
  obtain ⟨μ,hμ⟩ := h
  obtain ⟨ν,hν⟩ := g
  refine ⟨μ + ν, fun f => ⟨(hμ f).1.add_measure (hν f).1, ?_⟩⟩
  rw [integral_add_measure (hμ f).1 (hν f).1,(hμ f).2,(hν f).2]

theorem mul (h : FiniteLaw F) {c : ℝ} (hc : 0 ≤ c) : FiniteLaw (fun f => c * F f) := by
  obtain ⟨μ,hμ⟩ := h
  refine ⟨ENNReal.ofReal c • μ, fun f => ⟨(hμ f).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul,(hμ f).2]

theorem div (h : FiniteLaw F) {c : ℝ} (hc : 0 ≤ c) : FiniteLaw (fun f => F f / c) := by
  simpa only [div_eq_inv_mul] using h.mul (inv_nonneg.mpr hc)

theorem sum {ι : Type} (s : Finset ι) {L : ι → (ℝ → ℝ) → ℝ} (h : ∀ i, FiniteLaw (L i)) :
    FiniteLaw (fun f => ∑ i ∈ s, L i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

theorem guard (h : FiniteLaw F) (g : FiniteLaw G) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    FiniteLaw (fun f => guardClock c d (F f) (G f)) :=
  (h.mul (Real.exp_nonneg _)).add (g.mul (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd))))

end FiniteLaw

theorem Menu.law {k : ℕ} (d : Menu k) : FiniteLaw d.run :=
  FiniteLaw.sum (L := fun r f => d.mass r * f r.diff) Finset.univ
    (fun r => (FiniteLaw.point r.diff).mul (d.nonneg _))

theorem Menu.cycle_law {k : ℕ} (d : Menu k) : FiniteLaw d.cycle := by
  unfold cycle
  apply FiniteLaw.sum (L := fun r f => d.mass r *
    (f ((r.xy.val:ℝ) - r.xz.val) + f ((r.xz.val:ℝ) - r.xw.val) +
      f ((r.xw.val:ℝ) - r.xy.val)) / 3)
  intro r
  exact ((((FiniteLaw.point _).add (FiniteLaw.point _)).add (FiniteLaw.point _)).mul
    (d.nonneg _)).div (by norm_num)

theorem fair_law : FiniteLaw fair :=
  (((FiniteLaw.point _).add (FiniteLaw.point _)).add (FiniteLaw.point _)).div (by norm_num)

theorem rootTest_law (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split) :
    FiniteLaw (rootTest p m agg a b) := by
  unfold rootTest
  apply FiniteLaw.div _ (Nat.cast_nonneg _)
  generalize histories (size m - 1) m = l
  induction l with
  | nil => simpa using FiniteLaw.zero
  | cons h l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((FiniteLaw.point _).mul (Nat.cast_nonneg _)).add ih

theorem compare_law (p : Pattern) (m : ℕ) (agg : Bool) (s : Split) :
    FiniteLaw (compareRoots p m agg s) := by
  cases s <;> exact rootTest_law _ _ _ _ _

theorem Profile.pair_law (q : Profile) (agg : Bool) :
    FiniteLaw (q.pairSum agg) :=
  (((((compare_law _ _ _ _).add (compare_law _ _ _ _)).add (compare_law _ _ _ _)).add
    (compare_law _ _ _ _)).add (compare_law _ _ _ _)).add (compare_law _ _ _ _)

theorem Menu.one {k : ℕ} (d : Menu k) : d.run 1 = 1 := by simp [run,d.total]

theorem Menu.cycle_one {k : ℕ} (d : Menu k) : d.cycle 1 = 1 := by
  unfold cycle
  rw [← d.total]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.one_apply]
  ring

theorem rootTest_one (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split) (hm : 0 < count m) :
    rootTest p m agg a b 1 = 1 := by
  have h : (count m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [rootTest,div_eq_iff h,one_mul,count]
  simp [List.map_map,Function.comp_def]

theorem compare_one (p : Pattern) (m : ℕ) (agg : Bool) (s : Split) (hm : 0 < count m) :
    compareRoots p m agg s 1 = 1 := by
  cases s <;> exact rootTest_one _ _ _ _ _ hm

theorem shared_one (agg extra : Bool) (s : Split) : shared agg extra s 1 = 1 := by
  apply compare_one
  cases extra
  · rw [central_none.1]; decide
  · rw [central_extra.1]; decide

theorem distinct_one (agg i j : Bool) (s : Split) : distinct agg i j s 1 = 1 := by
  apply compare_one
  cases i <;> cases j
  · rw [doubles_none.1]; decide
  · rw [doubles_other.1]; decide
  · rw [doubles_one.1]; decide
  · rw [doubles_both.1]; decide

theorem Profile.pair_one (q : Profile) (agg : Bool) : q.pairSum agg 1 = 6 := by
  norm_num [pairSum,distinct_one]

theorem guard_one (c d : ℝ) : guardClock c d 1 1 = 1 := by simp [guardClock]

theorem fair_one : fair 1 = 1 := by norm_num [fair]

end LocusQuartets
