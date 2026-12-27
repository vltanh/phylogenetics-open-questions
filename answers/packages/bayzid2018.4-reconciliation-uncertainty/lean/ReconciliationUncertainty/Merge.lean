module

public import ReconciliationUncertainty.Defs

@[expose] public noncomputable section

namespace ReconciliationUncertainty
open ReconciliationUncertainty.Tree

private lemma join_formula {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (a b : Tree α) :
    expectedCost P stem d l (node a b) =
      expectedCost P stem d l a + expectedCost P stem d l b +
      splitWeight P stem d l (support a) (support b) +
      d * (internalWithin P (support a ∪ support b) -
        internalWithin P (support a) - internalWithin P (support b)) := by
  have hu : support (node a b) = support a ∪ support b := by simp [support, leaves]
  simp only [expectedCost, hu, localSplits, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons, splitWeight]
  ring

theorem merge_optima {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (allow : Finset α → Finset α → Prop) (X Y : Finset α)
    (a b : Tree α) (ha : admissible allow X a) (hb : admissible allow Y b)
    (hdisjoint : Disjoint X Y) (hallow : allow X Y)
    (optimalA : ∀ t, admissible allow X t → expectedCost P stem d l a ≤ expectedCost P stem d l t)
    (optimalB : ∀ t, admissible allow Y t → expectedCost P stem d l b ≤ expectedCost P stem d l t) :
    admissible allow (X ∪ Y) (node a b) ∧
    (∀ u v, admissible allow X u → admissible allow Y v →
      expectedCost P stem d l (node a b) ≤ expectedCost P stem d l (node u v)) := by
  refine ⟨⟨by simp [support, leaves, ← ha.1, ← hb.1], ?_, ?_⟩, ?_⟩
  · rw [leaves, List.nodup_append]
    refine ⟨ha.2.1, hb.2.1, fun {x} hx {y} hy e => ?_⟩
    subst y
    exact Finset.disjoint_left.mp hdisjoint (by rw [← ha.1]; simpa [support] using hx)
      (by rw [← hb.1]; simpa [support] using hy)
  · intro p hp
    simp only [localSplits, List.mem_append, List.mem_cons] at hp
    rcases hp with (rfl | h) | h
    · simpa only [ha.1, hb.1] using (show allow X Y from hallow)
    · exact ha.2.2 p h
    · exact hb.2.2 p h
  · intro u v hu hv
    rw [join_formula, join_formula, ha.1, hb.1, hu.1, hv.1]
    exact add_le_add_left (add_le_add_left (add_le_add (optimalA u hu) (optimalB v hv)) _) _

theorem certified_optimum {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (allow : Finset α → Finset α → Prop) (F : Finset α → ℝ)
    (base : ∀ x, F {x} = 0)
    (step : ∀ X Y, allow X Y → F (X ∪ Y) ≤ F X + F Y + splitWeight P stem d l X Y)
    (T : Tree α) (C : Finset α) (valid : admissible allow C T) :
    d * internalWithin P C + F C ≤ expectedCost P stem d l T ∧
    (d * internalWithin P C + F C = expectedCost P stem d l T ↔
      ∀ p ∈ localSplits T, F (p.1 ∪ p.2) = F p.1 + F p.2 + splitWeight P stem d l p.1 p.2) := by
  rcases valid with ⟨rfl, -, mem⟩
  induction T with
  | leaf x =>
    have eq : support (leaf x) = {x} := by simp [support, leaves]
    simp [expectedCost, localSplits, eq, base]
  | node u v hu hv =>
    have eq : support (node u v) = support u ∪ support v := by simp [support, leaves]
    simp only [localSplits, List.forall_mem_append, List.forall_mem_cons] at mem
    obtain ⟨lu, eu⟩ := hu mem.1.2
    obtain ⟨lv, ev⟩ := hv mem.2
    have top := step _ _ mem.1.1
    rw [eq, join_formula]
    refine ⟨by linarith, ?_⟩
    simp only [localSplits, List.forall_mem_append, List.forall_mem_cons, ← eu, ← ev]
    constructor
    · intro h
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨e, f⟩, g⟩
      linarith

end ReconciliationUncertainty
