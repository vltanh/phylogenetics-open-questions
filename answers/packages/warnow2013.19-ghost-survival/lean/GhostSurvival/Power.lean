module
public import GhostSurvival.Single
public import GhostSurvival.Calibration

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

section
variable {X : Type} {m : ℕ}

lemma test_close (reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ) (s t e : ℝ)
    (p q : Pair X) (bounded : boundedSurvival truth)
    (ok : ∀ i x, |dateSurvival reported i x - truth i x| ≤ e) :
    |crossProduct (dateSurvival reported) p q s t - crossProduct truth p q s t| ≤ 4*e :=
  determinant_with_estimation_error truth _ _ _ _ _ _ bounded (empirical_range reported) ok

def routeSum (A : BasalMixture X) (t : ℝ) := ∑ g ∈ A.ages, A.mass g * route A.base g t

lemma routeBound (A : BasalMixture X) (t : ℝ) : routeSum A t ≤ A.total :=
  sum_le_sum (fun _ hg => mul_le_of_le_one_right (A.nonneg _ hg) (route_range _ _ _ (A.older _ hg)).2)

variable [DecidableEq X]

lemma mixture_bound (A : BasalMixture X) (p : Pair X) (s : ℝ) (hs : A.base.root ≤ s) :
    mixedSurvival A p s ≤ (1-A.total)*A.base.ancestral s + A.total := by
  have max : A.base.native p s ≤ A.base.ancestral s := by
    rw [A.base.factors _ _ hs]
    exact mul_le_of_le_one_left (A.base.ancestral_positive s hs).le (A.base.native_range p _).2
  rw [mixedSurvival]
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left max (sub_nonneg.mpr A.subunit.le)) (routeBound A s)
  · have ne : A.base.ancestral s ≤ 1 := by
      rcases hs.eq_or_lt with rfl|h
      · exact A.base.ancestral_at_root.le
      exact (ancestry_lt _ _ h).le
    exact max.trans (by linarith [mul_le_of_le_one_right (total_pos A).le ne])

lemma mixed_det (A : BasalMixture X) (p q : Pair X)
    (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (s t : ℝ) (hs : A.base.root ≤ s) (ht : A.base.root ≤ t) :
    crossProduct (mixedSurvival A) p q s t =
      A.base.native p A.base.root * (A.base.ancestral s * routeSum A t -
        A.base.ancestral t * routeSum A s) := by
  unfold GhostSurvival.crossProduct routeSum
  simp only [mixedSurvival,hp,hq,ite_true,ite_false,
    A.base.factors p s hs,A.base.factors p t ht,A.base.factors q s hs,A.base.factors q t ht]
  ring

private lemma det_gap (A : BasalMixture X) (p q : Pair X)
    (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (s t loss : ℝ) (hs : A.base.root ≤ s) (ht : A.base.root ≤ t)
    (early : 1 - A.base.ancestral s ≤ loss)
    (signal : A.base.native p A.base.root * A.total * loss <
      crossProduct (mixedSurvival A) p q A.base.root t) :
    s ≤ t ∧ crossProduct (mixedSurvival A) p q A.base.root t -
      A.base.native p A.base.root * A.total * loss ≤ crossProduct (mixedSurvival A) p q s t := by
  have r : routeSum A A.base.root = A.total := sum_route_early A _ le_rfl
  rw [mixed_det A _ _ hp hq _ _ le_rfl ht,A.base.ancestral_at_root,r,one_mul] at signal ⊢
  rw [mixed_det A _ _ hp hq _ _ hs ht]
  have c := (A.base.native_range p A.base.root).1
  have small : 1 - A.base.ancestral s ≥ 0 := by
    rcases hs.eq_or_lt with rfl|h
    · simp [A.base.ancestral_at_root]
    exact sub_nonneg.mpr (ancestry_lt _ _ h).le
  constructor
  · by_contra! lt
    have late := A.base.ancestral_decreases ht hs lt
    have h : routeSum A t - A.base.ancestral t * A.total ≤ A.total * loss := by
      linarith [routeBound A t,mul_le_mul_of_nonneg_left
        (show 1-A.base.ancestral t ≤ loss by linarith) (total_pos A).le]
    exact (not_lt_of_ge (show _ ≤ A.base.native p A.base.root * A.total * loss by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left h c.le)) signal
  · have paid : (1-A.base.ancestral s) * routeSum A t ≤ A.total * loss := by
      rw [mul_comm]
      exact mul_le_mul (routeBound A t) early small (total_pos A).le
    have non := mul_le_mul_of_nonneg_left (routeBound A s) (A.base.ancestral_positive _ ht).le
    rw [mul_assoc (A.base.native p A.base.root) A.total,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) c.le
end

theorem calibrated_size {X : Type} {m : ℕ} (M : PureRoot X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, M.root ≤ dates p i)
    (modulus : ∀ p t, |M.native p (t+h) - M.native p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - M.native p t| ≤ delta) :
    ¬ Rejects reported s (errorAllowance delta cap h u m) := by
  obtain hs := cutoff_after_root dates reported M.root s h u clock bound spans
  rintro ⟨p,q,t,ht,reject⟩
  have ok := shift_calibration dates reported _ delta cap h u bound modulus empirical
  have check := test_close reported M.native s t _ p q
    (fun i x => ⟨(M.native_range i x).1.le,(M.native_range i x).2⟩) ok
  rw [native_determinant_vanishes M p q s t hs (hs.trans ht),sub_zero] at check
  exact reject.not_ge check

theorem mixture_power {X : Type} [DecidableEq X] {m : ℕ} (hm : 0 < m) (A : BasalMixture X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, A.base.root ≤ dates p i)
    (cont : ∀ p, Continuous (mixedSurvival A p))
    (modulus : ∀ p t, |mixedSurvival A p (t+h) - mixedSurvival A p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - mixedSurvival A p t| ≤ delta)
    (p q : Pair X) (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (t : ℝ) (ht : A.base.root ≤ t)
    (signal : let e := errorAllowance delta cap h u m
              8*e + A.base.native p A.base.root * A.total * ((e + cap*h + (u:ℝ)/m)/(1-A.total)) <
                crossProduct (mixedSurvival A) p q A.base.root t) :
    Rejects reported s (errorAllowance delta cap h u m) := by
  let e := errorAllowance delta cap h u m
  let L := (e + cap*h + (u:ℝ)/m)/(1-A.total)
  have hs := cutoff_after_root dates reported A.base.root s h u clock bound spans
  have ok := shift_calibration dates reported _ delta cap h u bound modulus empirical
  have non : 0 ≤ e := (abs_nonneg _).trans (ok p t)
  obtain ⟨r,high⟩ := cutoff_survival hm reported _ delta cap h s u clock cont modulus ok
  have early : 1 - A.base.ancestral s ≤ L := by
    apply (le_div_iff₀ (sub_pos.mpr (total_lt A))).mpr
    unfold e
    linarith [mixture_bound A r s hs]
  change 8*e + A.base.native p A.base.root * A.total * L < _ at signal
  obtain ⟨le,diff⟩ := det_gap A p q hp hq s t L hs ht early
    (by linarith)
  have near := (abs_le.mp (test_close reported (mixedSurvival A) s t e p q
    (fun i x => ⟨(mixed_range A i x).1.le,(mixed_range A i x).2⟩) ok)).1
  refine ⟨p,q,t,le,lt_of_lt_of_le ?_ (le_abs_self _)⟩
  change 4*e < _
  linarith

end GhostSurvivalProof
