import TransversionCount.Network

noncomputable section
open scoped BigOperators

namespace TransversionCount

theorem elementary_product (j : Fin 7) (a b : ℝ) (x y : Letter) :
    elementary j (multiply (a • unit x) (b • unit y)) =
      (a*b*multiplicationCoefficient x y (input j)) • unit (output j) := by
  ext k
  fin_cases j <;> fin_cases k <;>
    simp [elementary, multiply, productVec, multiplicationCoefficient,
      input, output, unit, smul_eq_mul] <;> ring

namespace Kind

theorem supports_nonempty (k : Kind) : (∃ a, k.supports a) ↔ k ≠ .zero := by
  cases k <;> simp [supports, Fin.exists_fin_succ]

set_option maxHeartbeats 4000000 in
/-- Finite transition certificate obtained from the actual multiplication table
and the seven elementary source operators. -/
theorem support_merge (l r : Kind) (c : Letter) :
    (merge l r).supports c ↔ ∃ a b : Letter, ∃ j : Fin 7,
      l.supports a ∧ r.supports b ∧ output j = c ∧
        multiplicationCoefficient a b (input j) ≠ 0 := by
  cases l <;> cases r <;> fin_cases c <;>
    norm_num [merge, supports, multiplicationCoefficient, productVec,
      input, output, unit, Pi.single_apply, Fin.exists_fin_succ]

end Kind

namespace Tree

theorem run_elementary (t : Tree) (d : t.Decor (Fin 7)) (w : t.Word) :
    t.run elementary d w = t.amplitude d w • unit (output (t.rootLabel d)) := by
  induction t with
  | leaf =>
      change unit (show Letter from w) (input d) • unit (output d) = _
      rw [unit_coordinate]
      change (if (show Letter from w) = input d then (1 : ℝ) else 0) • unit (output d) =
        (if input d = (show Letter from w) then (1 : ℝ) else 0) • unit (output d)
      by_cases hw : input d = (show Letter from w)
      · rw [ite_eq_left hw, ite_eq_left hw.symm]
      · rw [ite_eq_right hw, ite_eq_right (Ne.symm hw)]
  | fork l r il ir =>
      rw [run, il, ir, elementary_product]
      rfl

theorem amplitude_zero_of_ne_selected (t : Tree) (d : t.Decor (Fin 7))
    (w : t.Word) (h : w ≠ t.selectedWord d) : t.amplitude d w = 0 := by
  induction t with
  | leaf =>
      change (if input d = (show Letter from w) then (1 : ℝ) else 0) = 0
      exact if_neg (Ne.symm h)
  | fork l r il ir =>
      by_cases hl : w.1 = l.selectedWord d.2.1
      · have hr : w.2 ≠ r.selectedWord d.2.2 := by
          intro hr
          exact h (Prod.ext hl hr)
        simp [amplitude, ir d.2.2 w.2 hr]
      · simp [amplitude, il d.2.1 w.1 hl]

theorem run_zero_of_ne_selected (t : Tree) (d : t.Decor (Fin 7))
    (w : t.Word) (h : w ≠ t.selectedWord d) : t.run elementary d w = 0 := by
  rw [run_elementary, amplitude_zero_of_ne_selected t d w h, zero_smul]

theorem leaf_support (w c : Letter) :
    ((Tree.leaf).state w).supports c ↔ ∃ j : Fin 7,
      output j = c ∧ (Tree.leaf).amplitude j w ≠ 0 := by
  fin_cases w <;> fin_cases c <;>
    norm_num [state, amplitude, Kind.supports, input, output, Fin.exists_fin_succ]

/-- The automaton computes exactly the attainable nonzero boundary coordinates. -/
theorem support_iff_reachable (t : Tree) (w : t.Word) (c : Letter) :
    (t.state w).supports c ↔ ∃ d : t.Decor (Fin 7),
      output (t.rootLabel d) = c ∧ t.amplitude d w ≠ 0 := by
  induction t generalizing c with
  | leaf => exact leaf_support w c
  | fork l r il ir =>
      rw [state, Kind.support_merge]
      constructor
      · rintro ⟨a,b,j,ha,hb,hout,hcoef⟩
        obtain ⟨dl,hdl,hal⟩ := (il w.1 a).mp ha
        obtain ⟨dr,hdr,har⟩ := (ir w.2 b).mp hb
        refine ⟨(j,dl,dr),hout,?_⟩
        simp only [amplitude, hdl, hdr]
        exact mul_ne_zero (mul_ne_zero hal har) hcoef
      · rintro ⟨d,hout,hamp⟩
        have hp := mul_ne_zero_iff.mp hamp
        have hlr := mul_ne_zero_iff.mp hp.1
        exact ⟨output (l.rootLabel d.2.1), output (r.rootLabel d.2.2), d.1,
          (il _ _).mpr ⟨d.2.1,rfl,hlr.1⟩,
          (ir _ _).mpr ⟨d.2.2,rfl,hlr.2⟩,hout,hp.2⟩

theorem nonzero_state_iff (t : Tree) (w : t.Word) :
    t.state w ≠ .zero ↔ ∃ d : t.Decor (Fin 7), t.amplitude d w ≠ 0 := by
  rw [← Kind.supports_nonempty]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd,ha⟩ := (support_iff_reachable t w c).mp hc
    exact ⟨d,ha⟩
  · rintro ⟨d,ha⟩
    exact ⟨output (t.rootLabel d),
      (support_iff_reachable t w _).mpr ⟨d,rfl,ha⟩⟩

theorem state_zero_amplitude (t : Tree) (w : t.Word) (h : t.state w = .zero)
    (d : t.Decor (Fin 7)) : t.amplitude d w = 0 := by
  by_contra hn
  exact (nonzero_state_iff t w).mpr ⟨d,hn⟩ h

/-- Completeness of the basis: the model span is a coordinate subspace, because
pendant elementary maps isolate every reachable tensor word. -/
theorem mem_invariantSpace_iff_coordinates (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ ∀ w, t.state w ≠ .zero → v w = 0 := by
  classical
  constructor
  · intro hv w hw
    obtain ⟨d,hd⟩ := (nonzero_state_iff t w).mp hw
    have hsel : w = t.selectedWord d := by
      by_contra hn
      exact hd (amplitude_zero_of_ne_selected t d w hn)
    have hsum : t.relation elementary v d = v w • t.run elementary d w := by
      apply Finset.sum_eq_single w
      · intro z hz hzw
        rw [run_zero_of_ne_selected t d z (by simpa [← hsel] using hzw), smul_zero]
      · intro hn
        exact (hn (Finset.mem_univ w)).elim
    have he := congrFun (show t.relation elementary v d = 0 from hv d)
      (output (t.rootLabel d))
    rw [hsum, run_elementary] at he
    have hprod : v w * t.amplitude d w = 0 := by
      simpa [unit, smul_eq_mul] using he
    exact (mul_eq_zero.mp hprod).resolve_right hd
  · intro hv d
    apply Finset.sum_eq_zero
    intro w hw
    by_cases hz : t.state w = .zero
    · rw [run_elementary, state_zero_amplitude t w hz d, zero_smul, smul_zero]
    · rw [hv w hz, zero_smul]

/-- Full source-model characterization, including all linear combinations rather
than merely testing individual moment words. -/
theorem ordinary_iff_coordinates (t : Tree) (v : t.Word → ℝ) :
    t.OrdinaryInvariant v ↔ ∀ w, t.state w ≠ .zero → v w = 0 :=
  (mem_invariantSpace_iff_ordinary t v).symm.trans
    (mem_invariantSpace_iff_coordinates t v)

def invariantEquiv (t : Tree) : t.InvariantSpace ≃ₗ[ℝ] (t.zeroWords → ℝ) where
  toFun v w := v.1 w.1
  invFun f := ⟨fun w => if h : t.state w = .zero then f ⟨w,h⟩ else 0, by
    apply (mem_invariantSpace_iff_coordinates t _).mpr
    intro w hw
    simp [hw]⟩
  left_inv v := by
    apply Subtype.ext
    funext w
    by_cases hw : t.state w = .zero
    · simp [hw]
    · simp [hw, (mem_invariantSpace_iff_coordinates t v.1).mp v.2 w hw]
  right_inv f := by
    funext w
    simp [w.2]
    rfl
  map_add' v w := rfl
  map_smul' c v := rfl

theorem invariant_dimension (t : Tree) :
    Module.finrank ℝ t.InvariantSpace = Fintype.card t.zeroWords := by
  rw [(invariantEquiv t).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Tree
end TransversionCount
