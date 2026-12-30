module

public import DistanceMoments.Scan

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H : Type} [Fintype H] {p : H → ℝ} {s : Switch H} {i j h : H}
    {Z : Switch H → Metric X} {u : H → Metric X} {Q : Quartet X}
open scoped Classical

lemma Affine.solution (a : Affine Z u) (hp : Interior p) (q : Isolates Q u i) :
    (moments p Z Q).accepted ∧ Recovered (moments p Z Q) (p i) (u i) := by
  let m := moments p Z Q
  let k := Q.eval (u i)
  obtain ⟨v,t,g⟩ := a.identities p q
  have h : k ≠ 0 := q.1
  have h₁ := hp.var_pos i
  have vp : 0 < m.v := v.symm ▸ (show 0 < k^2 * variance (p i) from mul_pos (sq_pos_of_ne_zero h) h₁)
  have r : m.t / m.v = k * (1 - 2 * p i) := (div_eq_iff vp.ne').mpr t
  constructor
  · refine ⟨vp,?_⟩
    rw [a.residual p Q vp]
    have w (s) : (DistanceMoments.contrast p Z Q s)^2 - (m.t / m.v) * DistanceMoments.contrast p Z Q s - m.v = 0 := by
      rw [r,a.unique q,pow_two,mul_mul_mul_comm,← sq (noise p i s),noise_sq,v]
      unfold k
      ring
    unfold m at w
    simp only [w,zero_pow (by decide : 2 ≠ 0),expect_const]
  have z : m.gap = |k| := by
    rw [ContrastMoments.gap,r,show m.v = k^2 * variance (p i) from v]
    convert Real.sqrt_sq_eq_abs k using 2
    unfold variance
    ring
  change Recovered m _ _
  have t' : m.t = k * (1 - 2 * p i) * m.v := t
  have v' : m.v = k^2 * variance (p i) := v
  have b := vp.ne'
  have b' := h₁.ne'
  rcases h.lt_or_gt with l|l
  · right
    rw [abs_of_neg l] at z
    constructor
    · rw [ContrastMoments.prob,t',z]
      field_simp
      ring
    funext xy
    rw [ContrastMoments.vec,Pi.neg_apply,z,v',show m.g xy = k * variance (p i) * u i xy from g _]
    field_simp
  left
  rw [abs_of_pos l] at z
  constructor
  · rw [ContrastMoments.prob,t',z]
    field_simp
    ring
  funext xy
  rw [ContrastMoments.vec,z,v',show m.g xy = k * variance (p i) * u i xy from g _]
  field_simp

/-- `thm:scan` An exact fourth-moment test, signed recovery and the centered display law. -/
theorem Proof.moment_scan {X H : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (ha : Affine Z u)
    (hq : ∀ h, ∃ Q : Quartet X, Isolates Q u h) :
    (∀ Q : Quartet X, (moments p Z Q).accepted ↔ ∃ h, Isolates Q u h) ∧
    (∀ (Q : Quartet X) (h : H), Isolates Q u h →
      Recovered (moments p Z Q) (p h) (u h)) ∧
    (∀ s xy, Z s xy = mean p Z xy + ∑ h, ((if s h then 1 else 0) - p h) * u h xy) := by
  have _ := hq
  refine ⟨fun Q => ⟨ha.isolation hp,?_⟩,fun Q h t => (ha.solution hp t).2,?_⟩
  · rintro ⟨i,v⟩
    exact (ha.solution hp v).1
  exact fun s xy => sub_eq_iff_eq_add'.mp (ha.centered p s xy)

lemma identify_coeff (c : H → ℝ) (m : ∀ xy, (∑ i, c i * u i xy) = 0) (v : Isolates Q u h) :
    c h = 0 := by
  have r : (∑ i, c i * Q.eval (u i)) = 0 := by
    simp only [Quartet.eval,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,m,add_zero,sub_self]
  rw [sum_eq_single_of_mem h (mem_univ _)] at r
  · exact (mul_eq_zero.mp r).resolve_right v.1
  exact fun j _ d => by rw [v.2 _ d,mul_zero]

/-- `cor:independent` Isolating quartets imply independence and distinct displays. -/
theorem Proof.distinguish {X H : Type} [Fintype H] (Z : Switch H → Metric X) (u : H → Metric X)
    (a : Affine Z u) (q : ∀ h, ∃ Q, Isolates Q u h) :
    (∀ c : H → ℝ, (∀ xy, (∑ i, c i * u i xy) = 0) → ∀ i, c i = 0) ∧
    Function.Injective Z := by
  have k (c : H → ℝ) (m : ∀ xy, (∑ i, c i * u i xy) = 0) (i : H) : c i = 0 :=
    identify_coeff c m (q i).choose_spec
  refine ⟨k,?_⟩
  intro s t g
  funext i
  have l := k (fun h => bit (s h) - bit (t h)) (fun xy => by
    simp only [sub_mul,sum_sub_distrib,bit,ite_mul,one_mul,zero_mul,sub_eq_zero]
    exact add_left_cancel ((a s xy).symm.trans ((congrFun g xy).trans (a t xy)))) i
  cases v : s i <;> cases w : t i <;> simp_all only [bit,Bool.false_eq_true,↓reduceIte,
    sub_zero,zero_sub,neg_eq_zero,one_ne_zero]

end
end DistanceMoments
