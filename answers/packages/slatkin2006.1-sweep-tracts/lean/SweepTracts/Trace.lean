module

public import SweepTracts.PedigreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- `lem:founder` Single-founder condition forces all covered lineages to merge. -/
theorem founder (x : I → A) (s : List (A → I)) (S : Set A) (f : A)
    (hc : carriers x s S f) : ∀ a ∈ S, ancestor x s a = f := by
  induction s generalizing S with
  | nil => exact hc
  | cons step rest ih =>
    obtain ⟨T, h, ht⟩ := hc
    exact fun a ha => ih T ht _ (h a ha)

theorem trace_size (x : I → A) (s : List (A → I)) (a : A) :
    (traceRows x s a).card ≤ s.length := by
  induction s generalizing a with
  | nil => simp [traceRows]
  | cons step tail ih =>
    rw [traceRows, List.length_cons]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih _))

theorem trace_preserve (x y : I → A) (s : List (A → I)) (a : A)
    (h : ∀ i ∈ traceRows x s a, y i = x i) : ancestor y s a = ancestor x s a := by
  induction s generalizing a with
  | nil => rfl
  | cons step rest ih =>
    rw [traceRows] at h
    rw [ancestor, ancestor, h _ (Finset.mem_insert_self ..)]
    exact ih _ (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `lem:founder` Rows sufficient for simultaneous capture of given entrance pairs. -/
theorem core_certificate (x : I → A) (s : List (A → I)) (f : A)
    (hc : carriers x s Set.univ f) (E : Finset (A × A)) :
    (coreRows x s E).card ≤ 2 * s.length * E.card ∧
    ∀ y : I → A, (∀ i ∈ coreRows x s E, y i = x i) →
      ∀ z ∈ E, ancestor y s z.1 = f ∧ ancestor y s z.2 = f := by
  constructor
  · refine le_trans Finset.card_biUnion_le ?_
    rw [mul_comm _ E.card, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun z _ => ?_)
    exact le_trans (Finset.card_union_le _ _) (by
      rw [two_mul]
      exact Nat.add_le_add (trace_size ..) (trace_size ..))
  · intro y hy z hz
    have hp : ∀ i ∈ traceRows x s z.1 ∪ traceRows x s z.2, y i = x i :=
      fun i hi => hy i (Finset.mem_biUnion.mpr ⟨z, hz, hi⟩)
    have hs := founder x s Set.univ f hc
    constructor
    · exact (trace_preserve x y s _ fun i hi => hp i (Finset.mem_union_left _ hi)).trans
        (hs _ trivial)
    · exact (trace_preserve x y s _ fun i hi => hp i (Finset.mem_union_right _ hi)).trans
        (hs _ trivial)

private theorem exp_tangent (a b : ℝ) :
    Real.exp a * (1 + (b-a)) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a))
    (Real.exp_pos a).le
  rwa [← Real.exp_add, add_sub_cancel, add_comm (b-a)] at h

/-- `lem:grid` Exponential lower bound averaged over required row sets. -/
theorem simultaneous_capture {W : Type*} [Fintype W]
    (w : W → ℝ) (E : W → Finset (A × A)) (x : I → A) (s : List (A → I))
    (f : A) (d m : ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hc : carriers x s Set.univ f) (hd : 0 ≤ d)
    (he : ∑ i, w i * (E i).card ≤ m) :
    Real.exp (-2 * s.length * d * m) ≤ intact w E x s d := by
  let b := -2 * s.length * d
  have hb : b ≤ 0 := by unfold b; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.length) hd]
  have h : Real.exp (b*m) ≤ ∑ i, w i * (Real.exp (b*m) + Real.exp (b*m)*b*((E i).card-m)) := by
    simp_rw [mul_add, ← mul_assoc, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hstep : ∑ i, w i * Real.exp (b*m) * b * (E i).card =
        (∑ i, w i * (E i).card) * Real.exp (b*m) * b := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hstep, hw₁, one_mul]
    have hm := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right he
      (Real.exp_pos (b*m)).le) hb
    linarith
  refine le_trans h (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)))
  have ht := exp_tangent (b*m) (b*(E i).card)
  refine le_trans (b := Real.exp (b*(E i).card)) ?_ ?_
  · linarith only [ht]
  · apply Real.exp_le_exp.mpr
    have hsz : ((coreRows x s (E i)).card : ℝ) ≤ 2 * s.length * (E i).card := by
      exact_mod_cast (core_certificate x s f hc (E i)).1
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hsz hd]

end SweepTracts
