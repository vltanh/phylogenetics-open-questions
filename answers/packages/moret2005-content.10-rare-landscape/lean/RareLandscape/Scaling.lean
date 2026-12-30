module

public import RareLandscape.Maximum

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]

lemma poly_scale (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (z : Times V) (y : Pattern X S) (a : ℝ) :
    LeadingPoly T P.pi F.Q (fun e => a * z e) y =
      a ^ MinCount T F.Q y * LeadingPoly T P.pi F.Q z y := by
  classical
  unfold LeadingPoly
  rw [mul_sum]
  refine sum_congr rfl fun η hη => ?_
  have h := (mem_filter.mp hη).2.2
  let d (e : V × V) := JumpDistance F.Q (η e.1) (η e.2)
  let c (e : V × V) := JumpCoefficient F.Q (η e.1) (η e.2)
  have eprod (e : V × V) :
      c e * (a * z e) ^ d e = a ^ d e * (c e * z e ^ d e) := by
    rw [mul_pow,mul_left_comm]
  change P.pi (η T.root) * (∏ e ∈ T.arcs, c e * (a * z e) ^ d e) =
    a ^ MinCount T F.Q y * (P.pi (η T.root) * ∏ e ∈ T.arcs, c e * z e ^ d e)
  simp_rw [eprod]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← h,mul_left_comm]
  rfl

variable [Fintype X] [DecidableEq X]

lemma feasible_scale (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (z : Times V) (hz : Feasible P F T z) (a : ℝ) (ha : 0 < a) :
    Feasible P F T (fun e => a * z e) := by
  refine ⟨fun e he => mul_nonneg ha.le (hz.1 e he), fun y hy => ?_⟩
  rw [poly_scale]
  exact mul_pos (pow_pos ha _) (hz.2 y hy)

lemma coeff_scale (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (z : Times V) (hz : Feasible P F T z) (a : ℝ) (ha : 0 < a) :
    CoeffScore P F T (fun e => a * z e) = CoeffScore P F T z +
      K P F T * Real.log a - ExitRate P.pi F.Q * Length T z * (a - 1) := by
  have hlen : Length T (fun e => a * z e) = a * Length T z := by
    rw [Length,Length,mul_sum]
  have gain : (∑ y ∈ SinglePatterns P,
      Weight P y * Real.log (LeadingPoly T P.pi F.Q (fun e => a * z e) y)) =
      K P F T * Real.log a +
        ∑ y ∈ SinglePatterns P, Weight P y * Real.log (LeadingPoly T P.pi F.Q z y) := by
    rw [K,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [poly_scale,Real.log_mul (pow_pos ha _).ne' (hz.2 y hy).ne',Real.log_pow,
      mul_add,mul_assoc]
  unfold CoeffScore
  rw [gain,hlen]
  ring

lemma maximizer_length (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hγ : 0 < ExitRate P.pi F.Q) (z : Times V) (hz : Maximizer P F T z) :
    Length T z = K P F T / ExitRate P.pi F.Q := by
  let f (a : ℝ) := K P F T * Real.log a - ExitRate P.pi F.Q * Length T z * a
  have hmax : IsLocalMax f 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    have h := hz.2 _ (feasible_scale P F T z hz.1 a ha)
    rw [coeff_scale P F T z hz.1 a ha] at h
    unfold f
    rw [Real.log_one]
    linarith
  have h := hmax.hasDerivAt_eq_zero
    (((Real.hasDerivAt_log one_ne_zero).const_mul (K P F T)).sub
      ((hasDerivAt_id' (1 : ℝ)).const_mul (ExitRate P.pi F.Q * Length T z)))
  rw [eq_div_iff hγ.ne']
  rw [inv_one,mul_one,mul_one] at h
  linarith

end RareLandscapeProof
