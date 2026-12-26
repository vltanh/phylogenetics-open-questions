import TransversionCount.Source

noncomputable section
open scoped BigOperators

namespace TransversionCount

theorem fixedStem_strict : Strict fixedStem := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fixedStem, sourceMatrix, operator, toStates, fromStates, unit, Pi.single_apply]

theorem fixedStem_injective : Function.Injective (operator fixedStem) := by
  intro x y h
  ext i
  have he := congrFun h i
  fin_cases i <;> simp [operator, fixedStem] at he ⊢ <;> linarith

namespace Tree

variable {A B : Type*}

theorem run_mapDecor (f : A → B) (op : B → Vec →ₗ[ℝ] Vec)
    (t : Tree) (d : t.Decor A) (w : t.Word) :
    t.run (fun a => op (f a)) d w = t.run op (t.mapDecor f d) w := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp only [run, mapDecor, il, ir]

theorem frameDecor_strict (t : Tree) (d : t.Decor (Fin 7)) :
    t.allLabels Strict (t.mapDecor frameParams d) := by
  induction t with
  | leaf => exact frame_strict d
  | fork l r il ir => exact ⟨frame_strict d.1, il d.2.1, ir d.2.2⟩

/-- Exact multilinear expansion over a finite family of local operators. -/
theorem network_expansion [Fintype B]
    (opA : A → Vec →ₗ[ℝ] Vec) (opB : B → Vec →ₗ[ℝ] Vec)
    (weight : A → B → ℝ)
    (hexp : ∀ a x, opA a x = ∑ b, weight a b • opB b x)
    (t : Tree) (d : t.Decor A) (w : t.Word) :
    t.run opA d w = ∑ e : t.Decor B,
      t.networkWeight weight d e • t.run opB e w := by
  induction t with
  | leaf => exact hexp d (unit w)
  | fork l r il ir =>
      simp only [run, il d.2.1 w.1, ir d.2.2 w.2]
      rw [hexp]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
      change _ = ∑ e : B × (l.Decor B × r.Decor B),
        (weight d.1 e.1 * l.networkWeight weight d.2.1 e.2.1 *
          r.networkWeight weight d.2.2 e.2.2) •
          opB e.1 (multiply (l.run opB e.2.1 w.1) (r.run opB e.2.2 w.2))
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      ring

theorem relation_expansion [Fintype B]
    (opA : A → Vec →ₗ[ℝ] Vec) (opB : B → Vec →ₗ[ℝ] Vec)
    (weight : A → B → ℝ)
    (hexp : ∀ a x, opA a x = ∑ b, weight a b • opB b x)
    (t : Tree) (v : t.Word → ℝ) (d : t.Decor A) :
    t.relation opA v d = ∑ e : t.Decor B,
      t.networkWeight weight d e • t.relation opB v e := by
  simp only [relation, network_expansion opA opB weight hexp,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro w hw
  rw [mul_comm (v w)]

/-- Actual strictly positive source matrices and seven elementary operators have
exactly the same homogeneous linear invariants. -/
theorem mem_invariantSpace_iff_source (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ t.SourceInvariant v := by
  constructor
  · intro hv d hd
    rw [relation_expansion operator elementary operatorWeights operator_decomposition]
    have hz : ∀ e : t.Decor (Fin 7), t.relation elementary v e = 0 := hv
    simp only [hz, smul_zero, Finset.sum_const_zero]
  · intro hv d
    have hf : ∀ e : t.Decor (Fin 7), t.relation positiveFrame v e = 0 := by
      intro e
      have h := hv (t.mapDecor frameParams e) (frameDecor_strict t e)
      unfold relation at h ⊢
      change (∑ w, v w • t.run (fun a => operator (frameParams a)) e w) = 0
      simp_rw [run_mapDecor frameParams operator]
      exact h
    rw [relation_expansion elementary positiveFrame frameWeights elementary_interpolation]
    simp only [hf, smul_zero, Finset.sum_const_zero]

theorem run_eq_root (op : A → Vec →ₗ[ℝ] Vec) (t : Tree)
    (d : t.Decor A) (w : t.Word) :
    t.run op d w = op (t.rootLabel d) (t.runUnstem op d w) := by
  cases t <;> rfl

theorem runUnstem_setRoot (op : A → Vec →ₗ[ℝ] Vec) (a : A) (t : Tree)
    (d : t.Decor A) (w : t.Word) :
    t.runUnstem op (t.setRoot a d) w = t.runUnstem op d w := by
  cases t <;> rfl

theorem rootLabel_setRoot (a : A) (t : Tree) (d : t.Decor A) :
    t.rootLabel (t.setRoot a d) = a := by
  cases t <;> rfl

theorem allLabels_setRoot (P : A → Prop) (a : A) (ha : P a) (t : Tree)
    (d : t.Decor A) (hd : t.allLabels P d) : t.allLabels P (t.setRoot a d) := by
  cases t with
  | leaf => exact ha
  | fork l r => exact ⟨ha,hd.2.1,hd.2.2⟩

/-- The extra incoming root stem is harmless even on the strict stochastic domain. -/
theorem source_iff_ordinary (t : Tree) (v : t.Word → ℝ) :
    t.SourceInvariant v ↔ t.OrdinaryInvariant v := by
  constructor
  · intro hv d hd
    have hz := hv (t.setRoot fixedStem d)
      (allLabels_setRoot Strict fixedStem fixedStem_strict t d hd)
    have he : operator fixedStem (∑ w, v w • t.runUnstem operator d w) =
        operator fixedStem 0 := by
      simpa only [relation, run_eq_root, rootLabel_setRoot, runUnstem_setRoot,
        ← map_smul, ← map_sum, map_zero] using hz
    exact fixedStem_injective he
  · intro hv d hd
    have hz := hv d hd
    simpa only [relation, run_eq_root, ← map_smul, ← map_sum, hz, map_zero]

theorem mem_invariantSpace_iff_ordinary (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ t.OrdinaryInvariant v :=
  (mem_invariantSpace_iff_source t v).trans (source_iff_ordinary t v)

/-- The ordinary definition is precisely vanishing of all nucleotide-state
conditional expectations, with arbitrary root distributions. -/
theorem ordinary_iff_nucleotide_relations (t : Tree) (v : t.Word → ℝ) :
    t.OrdinaryInvariant v ↔
      ∀ d : t.Decor Params, t.allLabels Strict d → ∀ i : Letter,
        (∑ w, v w * toStates (t.runUnstem operator d w) i) = 0 := by
  constructor
  · intro hv d hd i
    simpa only [← toStates_sum, hv d hd, toStates_zero, Pi.zero_apply]
  · intro hv d hd
    apply toStates_injective
    ext i
    rw [toStates_sum, toStates_zero]
    exact hv d hd i

end Tree
end TransversionCount
