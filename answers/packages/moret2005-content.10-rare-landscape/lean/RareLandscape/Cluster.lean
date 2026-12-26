module

public import RareLandscape.Near

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

omit [Fintype V] in
lemma log_coeff_limit (m : I → Pattern X S → ℝ) (u : Pattern X S → ℝ)
    (hm : ∀ y ∈ SinglePatterns P, Tendsto (fun i => m i y) l (𝓝 (u y)))
    (hu : ∀ y ∈ SinglePatterns P, 0 < u y) :
    Tendsto (fun i => LogCoeff P (m i)) l (𝓝 (LogCoeff P u)) :=
  tendsto_finsetSum _ fun y hy => ((hm y hy).log (hu y hy).ne').const_mul _

lemma coeff_from_above (w : Times V) (hw : Feasible P F T w) :
    Tendsto (fun δ => C1 P + LogCoeff P (fun y => LeadingPoly T P.pi F.Q w y + δ) -
      ExitRate P.pi F.Q * Length T w) RightZero (𝓝 (C1 P + CoeffScore P F T w)) := by
  have hh := log_coeff_limit P
    (fun δ y => LeadingPoly T P.pi F.Q w y + δ) (LeadingPoly T P.pi F.Q w)
    (l := RightZero) (fun y _ => by simpa using right_tends.const_add (LeadingPoly T P.pi F.Q w y))
    hw.2
  rw [CoeffScore,← add_sub_assoc]
  exact (hh.const_add _).sub_const _

lemma coeff_from_inside (v : Times V) (hv : Feasible P F T v) :
    Tendsto (fun δ => CoeffScore P F T (fun e => v e + δ)) RightZero
      (𝓝 (CoeffScore P F T v)) := by
  let z (δ : ℝ) (e : V × V) := v e + δ
  have hz (e) (_ : e ∈ T.arcs) : Tendsto (fun δ => z δ e) RightZero (𝓝 (v e)) := by
    simpa [z] using right_tends.const_add (v e)
  have hh := log_coeff_limit P
    (fun δ => LeadingPoly T P.pi F.Q (z δ)) (LeadingPoly T P.pi F.Q v)
    (fun y _ => poly_converges P F T z v hz y) hv.2
  exact hh.sub ((length_limit T z v hz).const_mul _)

lemma cluster_ineq [l.NeBot] (t : I → Times V) (ht : Approaching P F T l ε t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t i) e) l (𝓝 (w e)))
    (u : Pattern X S → ℝ) (hu : ∀ y, LeadingPoly T P.pi F.Q w y < u y)
    (v : Times V) (hv : ∀ e ∈ T.arcs, 0 < v e) :
    CoeffScore P F T v ≤ LogCoeff P u - ExitRate P.pi F.Q * Length T w := by
  obtain ⟨G,hG,hg⟩ := near_proxy P F T t ht he w hw hz u hu
  have h := le_of_tendsto_of_tendsto (trial_limit P F T v hv he) hG
    ((trial_below P F T he v hv).and hg |>.mono (fun _ h => h.1.trans h.2))
  linarith

lemma cluster_feasible [l.NeBot] (t : I → Times V) (ht : Approaching P F T l ε t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t i) e) l (𝓝 (w e))) :
    Feasible P F T w := by
  classical
  refine ⟨hw,fun y hy => ?_⟩
  by_contra! h
  let v : Times V := fun _ => 1
  let R := LeadingPoly T P.pi F.Q w
  let B := ∑ x ∈ (SinglePatterns P).erase y, Weight P x * log (R x + 1)
  let c := CoeffScore P F T v + ExitRate P.pi F.Q * Length T w - B - 1
  let u := fun x => if x = y then exp (c / Weight P y) else R x + 1
  have hu (x) : R x < u x := by
    by_cases hx : x = y
    · subst x
      rw [show u y = exp (c / Weight P y) by simp [u]]
      exact h.trans_lt (exp_pos _)
    simp [u,hx]
  have h₁ := cluster_ineq P F T t ht he w hw hz u hu v (fun _ _ => zero_lt_one)
  have hp : 0 < Weight P y := (mem_filter.mp hy).2
  have h₂ : LogCoeff P u = c+B := by
    rw [LogCoeff,← add_sum_erase _ _ hy,show u y = exp (c / Weight P y) by simp [u],
      log_exp,mul_div_cancel₀ _ hp.ne']
    refine congrArg _ <| sum_congr rfl fun x hx => ?_
    simp [u,(mem_erase.mp hx).1]
  rw [h₂] at h₁
  unfold c at h₁
  linarith

lemma family_maximum [l.NeBot] (t : I → Times V) (ht : Approaching P F T l ε t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t i) e) l (𝓝 (w e))) :
    Maximizer P F T w := by
  have hf := cluster_feasible P F T t ht he w hw hz
  refine ⟨hf,fun v hv => ?_⟩
  have hu := (coeff_from_inside P F T v hv).const_add (C1 P)
  have hh := coeff_from_above P F T w hf
  apply le_of_add_le_add_left (a := C1 P)
  refine le_of_tendsto_of_tendsto hu hh ?_
  filter_upwards [right_pos] with δ hδ
  have h := cluster_ineq P F T t ht he w hw hz
    (fun y => LeadingPoly T P.pi F.Q w y + δ) (fun _ => lt_add_of_pos_right _ hδ)
    (fun e => v e + δ) (fun e h => add_pos_of_nonneg_of_pos (hv.1 _ h) hδ)
  linarith

lemma cluster_maximum [l.NeBot] (t : ℝ → Times V) (ht : NearOptimal P F T t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t (ε i)) e) l (𝓝 (w e))) :
    Maximizer P F T w :=
  family_maximum P F T (t ∘ ε) (near_family P F T t ht he) he w hw hz

lemma coeff_value (w : Times V) (hw : Maximizer P F T w) :
    CoeffMax P F T = CoeffScore P F T w := by
  let E := {r | ∃ z, NonnegTimes T z ∧
    (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y) ∧ r = CoeffScore P F T z}
  have hh : CoeffScore P F T w ∈ E := ⟨_,hw.1.1,hw.1.2,rfl⟩
  have hu : ∀ r ∈ E, r ≤ CoeffScore P F T w := by
    rintro _ ⟨v,hv,h,rfl⟩
    exact hw.2 v ⟨hv,h⟩
  exact le_antisymm (csSup_le ⟨_,hh⟩ hu) (le_csSup ⟨_,hu⟩ hh)

lemma cluster_limit [l.NeBot] (t : I → Times V) (ht : Approaching P F T l ε t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t i) e) l (𝓝 (w e))) :
    Tendsto (fun i => ProfileTerm P F T (ε i)) l (𝓝 (C1 P + CoeffMax P F T)) := by
  have hmax := family_maximum P F T t ht he w hw hz
  rw [coeff_value P F T w hmax]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨δ,hδ,h⟩ := (right_pos.and (((coeff_from_inside P F T w hmax.1).const_add
      (C1 P)).eventually_const_lt ha)).exists
    let v : Times V := fun e => w e + δ
    have hv (e) (h : e ∈ T.arcs) : 0 < v e := add_pos_of_nonneg_of_pos (hw _ h) hδ
    filter_upwards [(trial_limit P F T v hv he).eventually_const_lt h,
      trial_below P F T he v hv] with i hi hi' using hi.trans_le hi'
  · intro a ha
    obtain ⟨δ,hδ,h⟩ := (right_pos.and
      ((coeff_from_above P F T w hmax.1).eventually_lt_const ha)).exists
    obtain ⟨G,hG,hg⟩ := near_proxy P F T t ht he w hw hz
      (fun y => LeadingPoly T P.pi F.Q w y + δ) (fun _ => lt_add_of_pos_right _ hδ)
    filter_upwards [hg,hG.eventually_lt_const h] with i hi hi' using hi.trans_lt hi'

end RareLandscapeProof
