module

public import GallCoverage.StarDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma early_rule {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (resolution a 0 c).strict ∧ (resolution a 0 c).zone = .early ∧
      (resolution a 0 c).signal = c := by
  have he : (resolution a 0 c).zone = .early := by
    simp only [Trio.zone,resolution]
    exact ite_eq_left ⟨by linarith,by linarith⟩
  refine ⟨.inr (.inl ⟨?_,?_⟩),he,?_⟩
  · simp [resolution,ha]
  · simp [resolution,hc]
  · rw [Trio.signal,he]
    simp [resolution]

lemma late_rule {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (resolution 0 b c).strict ∧ (resolution 0 b c).zone = .late ∧
      (resolution 0 b c).signal = b := by
  have he : (resolution 0 b c).zone = .late := by
    simp [Trio.zone,resolution,hb,hc,not_lt_of_gt hb]
  refine ⟨.inl ⟨?_,?_⟩,he,?_⟩
  · simp [resolution,hb]
  · simp [resolution,hc]
  · rw [Trio.signal,he]
    simp [resolution]

lemma across_rule {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (resolution a b 0).strict ∧ (resolution a b 0).zone = .across ∧
      (resolution a b 0).signal = b := by
  have he : (resolution a b 0).zone = .across := by
    simp [Trio.zone,resolution,not_lt_of_gt ha,not_lt_of_gt hb]
  refine ⟨.inr (.inr ⟨?_,?_⟩),he,?_⟩
  · simp [resolution,ha]
  · simp [resolution,hb]
  · rw [Trio.signal,he]
    simp [resolution]

/-- `lem:signals` -/
theorem read_position {X : Type*} (s : PivotLaw X) (x : X) :
    (s.law x).strict ∧ (s.law x).zone = s.zone x ∧
    (s.law x).signal =
      if s.zone x = .late then s.q*((s.depth x-s.pivot)/(1-s.pivot))
      else (1-s.q)*s.depth x := by
  cases hz : s.zone x with
  | early =>
    simpa [PivotLaw.law,hz] using early_rule
      (mul_pos s.qlo (div_pos (sub_pos.mpr (s.early x hz)) (sub_pos.mpr (s.dhi x))))
      (mul_pos (sub_pos.mpr s.qhi) (s.dlo x))
  | late =>
    simpa [PivotLaw.law,hz] using late_rule
      (mul_pos s.qlo (div_pos (sub_pos.mpr (s.late x hz)) (sub_pos.mpr s.phi)))
      (mul_pos (sub_pos.mpr s.qhi) s.plo)
  | across =>
    simpa [PivotLaw.law,hz] using across_rule
      (mul_pos s.qlo s.plo) (mul_pos (sub_pos.mpr s.qhi) (s.dlo x))

/-- `lem:signals` -/
theorem read_order {X : Type*} (s : PivotLaw X) (x y : X) (same : s.zone x = s.zone y) :
    s.depth x < s.depth y ↔ (s.law x).signal < (s.law y).signal := by
  rw [(read_position s x).2.2,(read_position s y).2.2,same]
  by_cases h : s.zone y = .late
  · rw [ite_eq_left h,ite_eq_left h,mul_lt_mul_iff_right₀ s.qlo,
      div_lt_div_iff_of_pos_right (sub_pos.mpr s.phi),sub_lt_sub_iff_right]
  · rw [ite_eq_right h,ite_eq_right h,mul_lt_mul_iff_right₀ (sub_pos.mpr s.qhi)]

/-- `thm:star` -/
theorem star_identifies {X : Type*} (a b : PivotLaw X) (laws : ∀ x, a.law x = b.law x) :
    a.same b := by
  have z : a.zone = b.zone := by
    funext x
    rw [←(read_position a x).2.1,laws,(read_position b x).2.1]
  refine ⟨z,fun x y hz => ?_⟩
  rw [read_order a x y hz,read_order b x y (z ▸ hz),laws,laws]

/-- `lem:signals` -/
theorem tree_ties (a : ℝ) (ha : 0 < a) :
    ¬ (resolution a 0 0).strict ∧ ¬ (resolution 0 a 0).strict ∧
      ¬ (resolution 0 0 a).strict := by
  simp [Trio.strict,resolution,not_lt_of_gt ha]

/-- `thm:star` -/
theorem possible_marker {X : Type*} [DecidableEq X]
    (taxa : Finset X) (h k : X) (hk : k ∈ taxa) (large : 4 ≤ taxa.card)
    (same : ∀ T ⊆ taxa, T.card = 3 → (h ∈ T ↔ k ∈ T)) : h = k := by
  by_contra ne
  have bound : 3 ≤ (taxa.erase h).card := by
    by_cases hh : h ∈ taxa
    · rw [card_erase_of_mem hh]; omega
    · rw [erase_eq_of_notMem hh]; omega
  obtain ⟨T,sub,st,ct⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm ne,hk⟩)) (by simp : ({k} : Finset X).card ≤ 3)
    bound
  exact (mem_erase.mp (st ((same T (st.trans (erase_subset ..)) ct).mpr
    (sub (mem_singleton_self _))))).1 rfl

/-- `thm:star` -/
theorem ambiguous_triple :
    let p := resolution 0 ((1/2)*((3/4-1/2)/(1-1/2))) ((1-1/2)*(1/2))
    p.hy = p.py ∧ p.hp < p.py := by
  norm_num [resolution]

end GallCoverageProof
