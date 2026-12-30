module

public import ThreeStateBlocks.Moments

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma fromWords (z y : Params K) (n : ℕ)
    (same : ∀ ys : List Bool, ys.length = n → z.law ys = y.law ys) :
    ∀ xs : List (Option K), xs.length ≤ n → z.probes xs = y.probes xs :=
  observable z.pi z.P z.p y.pi y.P y.p (forkRows _ _ _).1 (forkRows _ _ _).1 n same

lemma readFour (z y : Params K) (hz : z.interior) (hy : y.interior)
    (same : ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys) :
    Same4 z y := by
  have he := fromWords z y 4 same
  have h : z.mu = y.mu := by
    rw [← firstMoment z hz, ← firstMoment y hy]
    exact he _ (by simp)
  refine ⟨h,?_,?_,?_,?_,?_,?_⟩
  · rw [← pairedMoment z hz 0, ← pairedMoment y hy 0, h]; exact he _ (by simp)
  · rw [← pairedMoment z hz 1, ← pairedMoment y hy 1, h]; exact he _ (by simp)
  · rw [← pairedMoment z hz 2, ← pairedMoment y hy 2, h]; exact he _ (by simp)
  · rw [← tripleMoment z hz 0 0, ← tripleMoment y hy 0 0, h]; exact he _ (by simp)
  · rw [← tripleMoment z hz 0 1, ← tripleMoment y hy 0 1, h]; exact he _ (by simp)
  · rw [← fourthMoment z hz, ← fourthMoment y hy, h]; exact he _ (by simp)

lemma leading (z : Params K) (hz : z.interior) (xs : List (Option K)) :
    z.probes (none::xs) = z.probes xs := by
  have hs : steady z.pi z.P :=
    (stationaryFork z.a z.b z.w ⟨hz.1,hz.2.1⟩ ⟨hz.2.2.1,hz.2.2.2.1⟩ hz.2.2.2.2).2.1.2.2
  unfold steady at hs
  simp only [Params.probes, observe, forecast, testRow, one_mul, Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, hs]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma trailing (z : Params K) (xs : List (Option K)) :
    z.probes (xs ++ [none]) = z.probes xs := by
  have hf : forecast z.P z.p (xs ++ [none]) = forecast z.P z.p xs := by
    induction xs with
    | nil =>
      have hP : unitRows z.P := (forkRows _ _ _).1
      unfold unitRows at hP
      simp [forecast, testRow, Matrix.mulVec, dotProduct, hP]
    | cons x xs ih =>
      simp only [List.cons_append, forecast, ih]
  unfold Params.probes observe
  rw [hf]

lemma simplifyFour (z : Params K) (hz : z.interior) :
    z.probes [] = 1 ∧ z.probes [some z.mu] = 0 ∧
    z.probes [some z.mu, some z.mu] = z.C 1 ∧
    z.probes [some z.mu, none, some z.mu] = z.C 2 ∧
    z.probes [some z.mu, none, none, some z.mu] = z.C 3 ∧
    z.probes [some z.mu, some z.mu, some z.mu] = z.T 1 1 ∧
    z.probes [some z.mu, some z.mu, none, some z.mu] = z.T 1 2 ∧
    z.probes [some z.mu, none, some z.mu, some z.mu] = z.T 1 2 ∧
    z.probes [some z.mu, some z.mu, some z.mu, some z.mu] = z.quad := by
  refine ⟨readFrame z hz _ _ _ _ (emptyForecast z), readFrame z hz _ _ _ _ (singleForecast z hz),
    pairedMoment z hz 0, pairedMoment z hz 1, pairedMoment z hz 2,
    tripleMoment z hz 0 0, tripleMoment z hz 0 1, ?_, fourthMoment z hz⟩
  refine (tripleMoment z hz 1 0).trans ?_
  unfold Params.T
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma shortTrailing (z : Params K) :
    z.probes [some z.mu,none] = z.probes [some z.mu] ∧
    z.probes [some z.mu,none,none] = z.probes [some z.mu,none] ∧
    z.probes [some z.mu,some z.mu,none] = z.probes [some z.mu,some z.mu] ∧
    z.probes [some z.mu,none,none,none] = z.probes [some z.mu,none,none] ∧
    z.probes [some z.mu,none,some z.mu,none] = z.probes [some z.mu,none,some z.mu] ∧
    z.probes [some z.mu,some z.mu,none,none] = z.probes [some z.mu,some z.mu,none] ∧
    z.probes [some z.mu,some z.mu,some z.mu,none] = z.probes [some z.mu,some z.mu,some z.mu] :=
  ⟨trailing z [_], trailing z [_,_], trailing z [_,_], trailing z [_,_,_],
    trailing z [_,_,_], trailing z [_,_,_], trailing z [_,_,_]⟩

/-- `lem:stats` The short moment list is equivalent to the four-symbol law. -/
theorem statsFour (z y : Params K) (hz : z.interior) (hy : y.interior) :
    Same4 z y ↔ ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys := by
  refine ⟨?_,readFour z y hz hy⟩
  intro h ys len
  apply fromProbes z.pi z.P z.p y.pi y.P y.p z.mu ys
  intro bs hl
  rw [len] at hl
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, bs = [a,b,c,d] := by
    match bs with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
  have hs (l : List Bool) :
      y.probes (l.map fun b => if b then some z.mu else none) =
      y.probes (l.map fun b => if b then some y.mu else none) := by rw [h.meanEq]
  change z.probes _ = y.probes _
  rw [hs]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [leading z hz, leading y hy, shortTrailing z, shortTrailing y,
      simplifyFour z hz, simplifyFour y hy, h.one, h.two, h.three,
      h.consecutive, h.spaced, h.fourth]

/-- `lem:stats` Five observed bits supply the additional covariance and evenly spaced triple. -/
theorem statsFive (z y : Params K) (hz : z.interior) (hy : y.interior)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    Same5 z y := by
  have he := fromWords z y 5 same
  have s4 : Same4 z y := (statsFour z y hz hy).mpr fun ys hl =>
    prefixLaw z.pi z.P z.p y.pi y.P y.p (forkRows _ _ _).1 (forkRows _ _ _).1 5
      same ys (by omega)
  refine ⟨s4,?_,?_⟩
  · rw [← pairedMoment z hz 3, ← pairedMoment y hy 3, s4.meanEq]; exact he _ (by simp)
  · rw [← tripleMoment z hz 1 1, ← tripleMoment y hy 1 1, s4.meanEq]; exact he _ (by simp)

end ThreeStateBlocks
