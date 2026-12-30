module

public import GeneratorGrowth.BridgeDefs
public import GeneratorGrowth.Ordered

public section
noncomputable section

namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

private theorem swap_children {V : Type*} [Fintype V] [DecidableEq V]
    {G : Raw V} {u v : V} {q : Equiv.Perm V}
    (out : outdegree G u ≤ 2) (he : Edge G u v) (hp : Preserves G q) (hu : q u = u) :
    q (q v) = v := by
  obtain ⟨a,b,_,slots⟩ := two_slot_row (fun w => (G u w).val) out
  have next (w : V) (hw : Edge G u w) : Edge G u (q w) := by
    have rel := hp u w
    rw [hu] at rel
    simpa only [Edge, ← rel] using hw
  have child (w : V) (hw : Edge G u w) : a = some w ∨ b = some w := by
    by_contra! h
    simp [Edge, slots w, h.1, h.2] at hw
  by_cases eq : q v = v
  · rw [eq,eq]
  have neq : q (q v) ≠ q v := fun h => eq (q.injective h)
  rcases child v he with rfl | rfl <;>
    rcases child (q v) (next v he) with h | h <;>
    rcases child (q (q v)) (next _ (next v he)) with hh | hh <;>
    grind

/-- Every vertex cycle of a root-preserving symmetry has power-of-two length. -/
theorem binary_cycles {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r : V}
    (hr : RootPattern G r) (ha : Ranked G) {p : Equiv.Perm V} (hp : Preserves G p)
    (v : V) : ∃ j : ℕ, Function.minimalPeriod p v = 2^j := by
  have pow_preserves (m : ℕ) : Preserves G (p^m) := by
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact (hp x y).trans (ih _ _)
  have reaches (w : V) (path : Walk (Edge G) r w) : ∃ i : ℕ, (p^(2^i)) w = w := by
    induction path with
    | refl =>
      refine ⟨0, ?_⟩
      simpa using root_unique hr (v := p r) ((iso_degrees p hp r).1.symm.trans hr.1)
    | @append x y _ edge ih =>
      obtain ⟨i, hi⟩ := ih
      have out : outdegree G x ≤ 2 := by
        by_cases h : x = r
        · simpa [h] using hr.2.1.le
        rcases hr.2.2 x h with h | h | h <;> omega
      refine ⟨i+1, ?_⟩
      rw [pow_succ, pow_mul, sq, Equiv.Perm.mul_apply]
      exact swap_children out edge (pow_preserves _) hi
  obtain ⟨i,hi⟩ := reaches v (root_reaches hr ha v)
  have per : Function.IsPeriodicPt p (2^i) v := by
    rw [Equiv.Perm.coe_pow] at hi
    exact hi
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp per.minimalPeriod_dvd
  exact ⟨j,hj⟩

/-- Isomorphism choices for the separate components over a permutation of attachment points. -/
theorem extension_count {I : Type*} [Fintype I] [DecidableEq I] {W : I → Type*}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] (G : ∀ i, Raw (W i)) (p : Equiv.Perm I) :
    Fintype.card (∀ i, {e : W i ≃ W (p i) // ∀ u v, G i u v = G (p i) (e u) (e v)}) =
      if ∀ i, GraphIso (G i) (G (p i)) then ∏ i, Fintype.card {q // Preserves (G i) q}
      else 0 := by
  classical
  split
  next ok =>
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    obtain ⟨e, h⟩ := ok i
    apply Fintype.card_congr
    refine ⟨fun f => ⟨f.1.trans e.symm, ?_⟩, fun q => ⟨q.1.trans e, ?_⟩,?_,?_⟩
    · intro u v
      rw [f.2 u v]
      simpa using (h (e.symm (f.1 u)) (e.symm (f.1 v))).symm
    · intro u v
      exact (q.2 u v).trans (h _ _)
    · intro f
      apply Subtype.ext
      ext x
      simp
    · intro q
      apply Subtype.ext
      ext x
      simp
  next bad =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun f => bad (fun i => ⟨(f i).1,(f i).2⟩)⟩

end GeneratorGrowth
