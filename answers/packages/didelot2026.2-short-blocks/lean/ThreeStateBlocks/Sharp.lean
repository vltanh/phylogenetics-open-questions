module

public import ThreeStateBlocks.Invert
public import ThreeStateBlocks.ForkRank

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma pairValues (a b p₀ m t x : K) (hx : 0 < x) :
    (pairModel a b p₀ m t x).m = m ∧ (pairModel a b p₀ m t x).tau = 2*t ∧
    (pairModel a b p₀ m t x).v = x^2-t^2 := by
  have he : (pairModel a b p₀ m t x).m = m := by
    simp [Params.m, pairModel]
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · unfold Params.tau
    rw [he]
    simp [pairModel]
    ring
  · simp [Params.v, pairModel]
    field_simp
    ring

lemma witnessData :
    witnessA.separated ∧ inRange witnessA ∧ 0 < witnessA.alpha ∧
    witnessB.separated ∧ inRange witnessB ∧ 0 < witnessB.alpha ∧ witnessA ≠ witnessB := by
  have a : (49 : ℝ) < Real.sqrt 2464 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2464), Real.sqrt_nonneg 2464]
  have a' : Real.sqrt 2464 < 50 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2464)]
  have b : (44 : ℝ) < Real.sqrt 1953 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1953), Real.sqrt_nonneg 1953]
  have b' : Real.sqrt 1953 < 45 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1953)]
  have hw (t x : ℝ) (hl : -x < t) (hr : t < x) :
      0 < (x+t)/(2*x) ∧ (x+t)/(2*x) < 1 := by
    have hx : 0 < 2*x := by linarith
    exact ⟨div_pos (by linarith) hx, (div_lt_one hx).mpr (by linarith)⟩
  have hw₁ := hw (13/170) (Real.sqrt 2464 / 170) (by linarith) (by linarith)
  have hw₂ := hw (-3/170) (Real.sqrt 1953 / 170) (by linarith) (by linarith)
  have hn : witnessA ≠ witnessB := by
    intro h
    have he := congrArg Params.a h
    norm_num [witnessA, witnessB, pairModel] at he
  refine ⟨?_,?_,?_,?_,?_,?_,hn⟩ <;>
    norm_num [Params.separated, Params.interior, inRange, witnessA, witnessB, Params.alpha,
      pairModel] <;> constructor <;> first | linarith | constructor <;> linarith

lemma witnessStats : Same4 witnessA witnessB := by
  have ⟨m,t,v⟩ := pairValues (4/9) (1/2) (9/170) (60/170) (13/170)
    (Real.sqrt 2464 / 170) (by positivity)
  have ⟨m',t',v'⟩ := pairValues (2/9) (4/9) (15/170) (69/170) (-3/170)
    (Real.sqrt 1953 / 170) (by positivity)
  rw [div_pow, Real.sq_sqrt (by norm_num)] at v v'
  unfold witnessA witnessB
  constructor <;>
    simp only [Params.quad, Params.C, Params.T, Params.mu, Params.A, Params.B,
      Params.phi, Params.psi, Params.c, Params.d, m, m', v, v', t, t'] <;>
    norm_num [Params.s, Params.r, Params.alpha, Params.beta, pairModel]

/-- `thm:sharp` Strictly ordered real means and positive modes allow an exact four-symbol ambiguity. -/
theorem fiveSharp :
    witnessA.separated ∧ inRange witnessA ∧ 0 < witnessA.alpha ∧
    witnessB.separated ∧ inRange witnessB ∧ 0 < witnessB.alpha ∧ witnessA ≠ witnessB ∧
    (∀ ys : List Bool, ys.length = 4 → witnessA.law ys = witnessB.law ys) ∧
    (∃ ys : List Bool, ys.length = 5 ∧ witnessA.law ys ≠ witnessB.law ys) := by
  obtain ⟨ha,ea,pa,hb,eb,pb,hn⟩ := witnessData
  refine ⟨ha,ea,pa,hb,eb,pb,hn,(statsFour _ _ ha.1 hb.1).mp witnessStats,?_⟩
  by_contra! h
  exact hn (fiveIdentify _ _ ha hb h)

/-- `cor:sharpfour` An ordered fork and a binary model agree through length three. -/
theorem orderedSharp (word : List Bool) (len : word.length = 3) :
    prob (start (1/2 : K) (1/3) (1/3)) (fork (1/2) (1/3) (1/3)) ![1/8,3/8,1/2] word =
    prob ![(3/5 : K),2/5] (binary (2/7) (3/7)) ![5/24,1/2] word := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, word = [x,y,z] := by
    match word with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  cases x <;> cases y <;> cases z <;>
    norm_num [prob, start, fork, binary, advance, density, Fin.sum_univ_succ]

end ThreeStateBlocks
