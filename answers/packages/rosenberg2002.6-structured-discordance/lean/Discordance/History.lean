module

public import Discordance.Rates
public import Discordance.HistoryDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {I J H Y : Type*} [Fintype Y]

/-- `thm:kernel` Copy selection, genealogy, mutation and calling give a normalized kernel. -/
theorem mechanism_law {O G X : Type*} [Fintype O] [Fintype G] [Fintype X]
    (M : Mechanism I O G X Y) : valid (historyKernel M) := by
  refine ⟨fun B h y => mul_nonneg ((M.select_law B).1 _)
    (mul_nonneg ((M.genealogy_law B h.1).1 _)
      (mul_nonneg ((M.mutation_law B h.1 h.2.1).1 _) ((M.caller_law h.2.2).1 y))), fun B => ?_⟩
  simp only [Fintype.sum_prod_type, historyKernel, ← mul_sum]
  simp_rw [fun x => (M.caller_law x).2, mul_one, fun o g => (M.mutation_law B o g).2,
    mul_one, fun o => (M.genealogy_law B o).2, mul_one, (M.select_law B).2]

variable [Fintype H]

lemma report_law {K : History I H Y} (hk : valid K) (B : Finset I) :
    probLaw (fun y => report K y B) := by
  refine ⟨fun y => sum_nonneg fun h _ => hk.1 B h y, ?_⟩
  unfold report
  rw [sum_comm, hk.2]

variable [Fintype I] [DecidableEq I] [Fintype J]

lemma exposure_law (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    probLaw (patternMass fun i => Real.exp (-(∑ j, a i j * t j))) :=
  pattern_prob _ (fun i => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sum_nonneg fun j _ => mul_nonneg (ha i j) (ht j)))⟩)

/-- `thm:data` The reported law is normalized at every nonnegative exposure. -/
theorem observation_law (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (K : History I H Y) (hk : valid K) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    probLaw (dataLaw a K t) := by
  have hw := exposure_law a ha t ht
  refine ⟨fun y => sum_nonneg fun B _ => mul_nonneg (hw.1 B) ((report_law hk B).1 y), ?_⟩
  unfold dataLaw responseAt expected
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun B _ => ?_) hw.2
  rw [← mul_sum, (report_law hk B).2, mul_one]

omit [Fintype Y] in
lemma selected_data (a : I → J → ℝ) (D : Finset Y) (K : History I H Y) (t : J → ℝ) :
    responseAt a (selected D K) t = ∑ y ∈ D, dataLaw a K t y := by
  simp only [responseAt, selected, expected, dataLaw, mul_sum]
  rw [sum_comm]

lemma marked_bounds (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (D : Finset Y) (g K : History I H Y) (hk : valid K)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    0 ≤ responseAt a (marked D g K) t ∧
      responseAt a (marked D g K) t ≤ responseAt a (selected D K) t := by
  have hw := exposure_law a ha t ht
  refine ⟨sum_nonneg fun B _ => mul_nonneg (hw.1 B) ?_, sum_le_sum fun B _ =>
    mul_le_mul_of_nonneg_left ?_ (hw.1 B)⟩
  · exact sum_nonneg fun y _ => sum_nonneg fun h _ => mul_nonneg (hk.1 B h y) (hg B h y).1
  · exact sum_le_sum fun y _ => sum_le_sum fun h _ =>
      mul_le_of_le_one_right (hk.1 B h y) (hg B h y).2

/-- `thm:data` A conditional event probability is in the unit interval and has the specified joint mass. -/
theorem attribution_law (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (D : Finset Y) (g K : History I H Y) (hk : valid K)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (hd : 0 < ∑ y ∈ D, dataLaw a K t y) :
    attribution a D g K t ∈ Set.Icc (0 : ℝ) 1 ∧
    attribution a D g K t * (∑ y ∈ D, dataLaw a K t y) = responseAt a (marked D g K) t := by
  rw [← selected_data] at hd ⊢
  obtain ⟨hn, hu⟩ := marked_bounds a ha D g K hk hg t ht
  exact ⟨⟨div_nonneg hn hd.le, (div_le_iff₀ hd).mpr (by simpa using hu)⟩,
    div_mul_cancel₀ _ hd.ne'⟩

variable {I' H' : Type*} [Fintype I'] [DecidableEq I'] [Fintype H']

omit [Fintype Y] in
/-- `thm:regions` Agreement of a finite set of marginal calls decides equality at all exposures. -/
theorem matches_law (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (L : History I' H' Y) :
    matchesData a K b L ↔ ∀ t, (∀ j, 0 ≤ t j) → dataLaw a K t = dataLaw b L t := by
  constructor
  · intro h t ht
    exact funext fun y => (real_cutoff a b _ _).mp (h y) t ht
  · intro h y
    exact (real_cutoff a b _ _).mpr (fun t ht => congrFun (h t ht) y)

/-- `thm:regions` The complete parameter set splits into separate rate and response constraints. -/
theorem fits_iff (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (F : Set (History I' H' Y)) (L : History I' H' Y) :
    L ∈ fits a K b F ↔ L ∈ F ∧ valid L ∧
      ∃ R : Blocks I I', realizes a b R ∧ ∀ y, balances (report K y) (report L y) R := by
  constructor
  · rintro ⟨hf, hv, hm⟩
    let R : Blocks I I' := fun i k => allCosts a b i = allCosts a b k
    have hr : realizes a b R := fun _ _ => Iff.rfl
    refine ⟨hf, hv, R, hr, fun y => ?_⟩
    have he := (panel_cutoff _ _ _ _).mp (hm y)
    obtain ⟨Q, hq, h⟩ := (rate_locus _ _ _ _).mp he
    have heq : Q = R := funext fun i => funext fun k => propext (hq i k)
    rwa [← heq]
  · rintro ⟨hf, hv, R, hr, h⟩
    exact ⟨hf, hv, fun y => (panel_cutoff _ _ _ _).mpr
      ((rate_locus a b _ _).mpr ⟨R, hr, h y⟩)⟩

end Discordance.Proof
