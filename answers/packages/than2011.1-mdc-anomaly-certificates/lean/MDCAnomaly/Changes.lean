module

public import MDCAnomaly.Spectrum
public import Mathlib.Algebra.Polynomial.RuleOfSigns

@[expose] public section
namespace MDCAnomaly
open Polynomial

private theorem variations (p : ℝ[X]) : p.signVariations ≤ p.support.card - 1 := by
  by_cases hz : p.eraseLead = 0
  · have h := eraseLead_add_monomial_natDegree_leadingCoeff p
    rw [hz, zero_add] at h
    rw [← h, signVariations_monomial]
    exact Nat.zero_le _
  have hc := Finset.card_pos.mpr (support_nonempty.mpr hz)
  have hd := card_support_eraseLead (f := p)
  have hi := variations p.eraseLead
  have hl := signVariations_le_eraseLead_succ p
  omega
termination_by p.support.card
decreasing_by rw [card_support_eraseLead]; omega

private theorem supports (k : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range k, monomial (rate i) (c i)).support ⊆ (Finset.range k).image rate := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine Finset.Subset.trans support_add ?_
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp (ih h)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hj'⟩
    · have e := Finset.mem_singleton.mp (support_monomial_subset _ _ h)
      exact Finset.mem_image.mpr ⟨k, by simp, e.symm⟩

private theorem rate_card (m : ℕ) (hm : 0 < m) :
    ((Finset.range (m+1)).image rate).card ≤ m := by
  have hne : ((Finset.range (m+1)).image rate).card ≠ (Finset.range (m+1)).card := by
    intro h
    have hinj := Finset.card_image_iff.mp h
    have he : 0 = (1 : ℕ) := hinj (by simp) (by simp [hm]) rfl
    omega
  have h := Nat.lt_of_le_of_ne Finset.card_image_le hne
  rwa [Finset.card_range, Nat.lt_succ_iff] at h

theorem edge_crossings (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ) (s t : Tree)
    (hs : varying m q s) :
    (∀ x, expected (q x) s t = expected (q x) s s) ∨
    ∃ Z : Finset ℝ, Z.card ≤ m - 1 ∧
      ∀ x, x ∈ Z ↔ 0 < x ∧ expected (q x) s t = expected (q x) s s := by
  obtain ⟨c, hc⟩ := score_spectrum m q s t hs
  let p := ∑ i ∈ Finset.range (m+1), monomial (rate i) (c i)
  have he (x : ℝ) : expected (q x) s t - expected (q x) s s = eval x p := by
    simp only [p, hc, eval_finsetSum, eval_monomial]
  by_cases hp : p = 0
  · exact Or.inl fun x => sub_eq_zero.mp (by rw [he, hp, eval_zero])
  right
  refine ⟨(p.roots.filter (0 < ·)).toFinset, ?_, ?_⟩
  · have h := roots_countP_pos_le_signVariations p
    rw [Multiset.countP_eq_card_filter] at h
    exact (Multiset.toFinset_card_le _).trans (h.trans ((variations p).trans
      (Nat.sub_le_sub_right ((Finset.card_le_card (supports _ c)).trans (rate_card m hm)) _)))
  · intro x
    rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hp, IsRoot.def, ← he,
      sub_eq_zero, and_comm]

theorem cherry_interpolation (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying 2 q s)
    (a b u : ℝ) :
    expected (q ((1-u)*a + u*b)) s t - expected (q ((1-u)*a + u*b)) s s =
      (1-u) * (expected (q a) s t - expected (q a) s s) +
        u * (expected (q b) s t - expected (q b) s s) := by
  obtain ⟨c, hc⟩ := score_spectrum 2 q s t hs
  simp only [hc]
  norm_num [rate, Finset.sum_range_succ]
  ring

theorem cherry_interval (strict : Bool) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying 2 q s)
    (a b u : ℝ) (hu : 0 < u) (hv : u < 1)
    (ha : survives strict (q a) s) (hb : survives strict (q b) s) :
    survives strict (q ((1-u)*a + u*b)) s := by
  intro t ht hx
  obtain ⟨ea, fa⟩ := ha t ht hx
  have eb := (hb t ht hx).1
  have he := cherry_interpolation q s t hs a b u
  have hy := mul_nonneg hu.le (sub_nonneg.mpr eb)
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr ea)]
  · intro hi eq
    apply fa hi
    by_contra h
    have g := mul_pos (sub_pos.mpr hv) (sub_pos.mpr (lt_of_le_of_ne ea (Ne.symm h)))
    linarith

end MDCAnomaly
