module

public import OrientedBlocks.Rigidity

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {b c : Parameters}

theorem same_parameters (hp : b.p = c.p) (hu : b.u = c.u) (hd : b.deletion = c.deletion)
    (hi : b.insertion = c.insertion) : b = c := by
  cases b
  cases c
  simp_all

theorem constant_margin (hb : valid b) (hc : valid c) (h : sameKernel b c) (i : Fin 2) :
    (1-b.p i)*(1-b.u i) = (1-c.p i)*(1-c.u i) := by
  simpa [margin,insertPgf,pgf_zero,hb.2.1.2,hb.2.2.2,hc.2.1.2,hc.2.2.2] using
    margin_eq hb hc h i (show (0:ℝ) ∈ Set.Icc 0 1 by simp)

theorem same_u (hb : valid b) (hc : valid c) (h : sameKernel b c) (hp : b.p = c.p) :
    b.u = c.u := by
  funext i
  have e := constant_margin hb hc h i
  rw [←hp] at e
  exact sub_right_injective (mul_left_cancel₀ (sub_pos.mpr (hb.1 i).2.1).ne' e)

theorem same_insertion (hb : valid b) (hc : valid c) (h : sameKernel b c) (hp : b.p = c.p)
    (hd : b.deletion = c.deletion) : b = c := by
  have hu := same_u hb hc h hp
  refine same_parameters hp hu hd (pgf_unique _ _ hb.2.2.1 hc.2.2.1 ?_)
  intro z hz
  have hz' := Set.Ioo_subset_Icc_self hz
  have e := margin_eq hb hc h 0 hz'
  simp only [margin,insertPgf,←hp,←hu,←hd] at e
  have hpos : 0 < 1-b.p 0 + b.p 0*pgf b.deletion z :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr (hb.1 0).2.1)
      (mul_nonneg (hb.1 0).1.le (pgf_range hb.2.1.1 hz').1)
  exact mul_left_cancel₀ (hb.1 0).2.2.1.ne' (add_left_cancel (mul_left_cancel₀ hpos.ne' e))

/-- `thm:inverse` Unequal survivals and variable deletion lengths suffice for identification from lengths alone. -/
theorem unequal_identification (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hv : varies b.deletion) (hne : b.p 0 ≠ b.p 1)
    (heq : sameLengthPgf count b c) : b = c := by
  have h := recover_kernel count hc hcount b c hb hc' heq
  have ho (b : Parameters) (v : valid b) (i : Fin 2) : 0 < odds (b.p i) :=
    odds_pos ⟨(v.1 i).1,(v.1 i).2.1⟩
  have hn : odds (b.p 0) ≠ odds (b.p 1) :=
    fun h => hne (odds_inj (hb.1 0).2.1 (hb.1 1).2.1 h)
  obtain ⟨h₀,h₁,hd⟩ := unequal_shape _ _ hb.2.1 hc'.2.1 hv _ _ _ _
    (ho _ hb 0) (ho _ hb 1) (ho _ hc' 0) (ho _ hc' 1) hn (cross_equal b c hb hc' h)
  refine same_insertion hb hc' h ?_ hd
  funext i
  apply odds_inj (hb.1 i).2.1 (hc'.1 i).2.1
  fin_cases i
  · exact h₀
  · exact h₁

/-- `thm:inverse` The nongeometric regime is a special case of the length inverse. -/
theorem unequal_branch_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hm : ∃ m, minSupport b.deletion m ∧ nonGeometric b.deletion m)
    (hm' : ∃ m, minSupport c.deletion m ∧ nonGeometric c.deletion m)
    (hne : b.p 0 ≠ b.p 1) (hne' : c.p 0 ≠ c.p 1)
    (heq : sameLengthPgf count b c) : b = c := by
  have _ := hm'
  have _ := hne'
  exact unequal_identification count hc hcount b c hb hc'
    (nongeometric_varies hb.2.1 hm) hne heq

/-- `lem:ratio` For variable deletion lengths the length law detects equality of survivals. -/
theorem equal_survivals (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hv : varies b.deletion) (heq : sameLengthPgf count b c) :
    b.p 0 = b.p 1 ↔ c.p 0 = c.p 1 := by
  have h := recover_kernel count hc hcount b c hb hc' heq
  have ha := odds_pos ⟨(hb.1 0).1,(hb.1 0).2.1⟩
  have hb' := odds_pos ⟨(hb.1 1).1,(hb.1 1).2.1⟩
  have hc₀ := odds_pos ⟨(hc'.1 0).1,(hc'.1 0).2.1⟩
  have eq := proportion_endpoint hb.2.1 hc'.2.1 (recover_proportion hb.2.1 hc'.2.1 hv
    ha hb' (cross_equal b c hb hc' h))
  constructor
  · intro h
    rw [←h] at eq
    exact odds_inj (hc'.1 0).2.1 (hc'.1 1).2.1
      (add_left_cancel (mul_left_cancel₀ (add_pos zero_lt_one ha).ne' eq))
  · intro h
    rw [←h] at eq
    exact odds_inj (hb.1 0).2.1 (hb.1 1).2.1
      (add_left_cancel (mul_right_cancel₀ (add_pos zero_lt_one hc₀).ne' eq.symm))
end OrientedBlocks
