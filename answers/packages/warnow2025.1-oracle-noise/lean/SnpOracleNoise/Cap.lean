module
public import SnpOracleNoise.Reset
public import SnpOracleNoise.Laws
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma not_solo (alt : Bool) (x : Pattern) (h : internalPattern alt x) :
    ¬solo x := by
  have sib : ∀ (t : Bool) (i : Fin 4), ∃ j, j ≠ i ∧ (leftSide t i ↔ leftSide t j) := by
    unfold leftSide
    decide
  rintro ⟨i,c,hc,h'⟩
  obtain ⟨j,hj,e⟩ := sib alt i
  exact hc (((h i j).mpr e).trans (h' j hj))

private lemma separate (alt : Bool) (x : Pattern) (h : internalPattern alt x) :
    ¬internalPattern (!alt) x := by
  intro j
  have clash := (h 0 1).symm.trans (j 0 1)
  cases alt <;> simp [leftSide] at clash

private lemma reset_gen (alt : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) :
    genuineMass alt tau 0 x = (if solo x then (1-3*tau/4)^2/4
        else if internalPattern alt x then distinguishingMass tau else 0) * (1/(4:ℝ)^4) := by
  obtain ⟨raw,p⟩ := reset_probabilities alt tau ht ht' x
  rw [conditionalSnp, raw, div_eq_iff (by norm_num : 1/(4:ℝ)^4 ≠ 0)] at p
  exact p

private lemma reset_legal (alt : Bool) (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (cap : distinguishingMass tau ≤ eta) :
    admissibleOracle eta (resetFalse alt tau) := by
  have hp : 0 ≤ distinguishingMass tau :=
    div_nonneg (mul_nonneg ht.le (by linarith)) (by norm_num)
  intro x
  unfold resetFalse
  split <;> simp [hp, cap, hp.trans cap]

private lemma accepted (alt : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) :
    observedMass alt tau 0 (resetFalse alt tau) (x, true) - genuineMass alt tau 0 x =
      if internalPattern (!alt) x then distinguishingMass tau * (1/(4:ℝ)^4) else 0 := by
  have raw := (reset_probabilities alt tau ht ht' x).1
  by_cases h : internalPattern (!alt) x
  · have no : ¬internalPattern alt x := by simpa using separate _ _ h
    simp [observedMass, resetFalse, raw, reset_gen alt tau ht ht', h, no, not_solo _ _ h]
  · simp [observedMass, resetFalse, h]

private lemma matching (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2) :
    observedMass false tau 0 (resetFalse false tau) =
      observedMass true tau 0 (resetFalse true tau) := by
  have hit (x : Pattern) : observedMass false tau 0 (resetFalse false tau) (x,true) =
      observedMass true tau 0 (resetFalse true tau) (x,true) := by
    have a := accepted false tau ht ht' x
    have b := accepted true tau ht ht' x
    rw [reset_gen _ tau ht ht'] at a b
    by_cases l : internalPattern false x
    · simp [l,not_solo _ _ l] at a b
      split_ifs at a b <;> linarith
    by_cases r : internalPattern true x
    · simp [l,r,not_solo _ _ r] at a b
      linarith
    simp [l,r] at a b
    linarith
  funext z
  obtain ⟨x,y⟩ := z
  cases y
  · have h := hit x
    simp only [observedMass, (reset_probabilities false tau ht ht' x).1,
      (reset_probabilities true tau ht ht' x).1, Bool.false_eq_true, ite_true, ite_false] at h ⊢
    rw [h]
  · exact hit x

theorem exact_cap (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
      observedMass false tau 0 f = observedMass true tau 0 g) ↔
      distinguishingMass tau ≤ eta := by
  have _endpoints := And.intro he₀ he₁
  constructor
  · rintro ⟨f,g,hf,hg,e⟩
    let x : Pattern := ![0,0,1,1]
    have l : internalPattern false x := by unfold internalPattern leftSide x; decide
    have r : ¬internalPattern true x := separate _ _ l
    have h := congrFun e (x,true)
    simp [observedMass, (reset_probabilities false tau ht ht' x).1,
      (reset_probabilities true tau ht ht' x).1, reset_gen _ tau ht ht',
      not_solo false x l, l, r] at h
    have lo := (snp_range false tau 0 ht (by linarith) le_rfl (by norm_num) x).2.2
    rw [(reset_probabilities false tau ht ht' x).1,reset_gen _ tau ht ht',
      ite_eq_right (not_solo false x l), ite_eq_left l] at lo
    linarith only [h,(hg x).2,mul_nonneg (hf x).1 (sub_nonneg.mpr lo)]
  · intro cap
    exact ⟨_,_,reset_legal false tau eta ht ht' cap, reset_legal true tau eta ht ht' cap,
      matching tau ht ht'⟩

theorem arbitrarily_small_noise (eta : ℝ) (he : 0 < eta) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1/2 ∧
      admissibleOracle eta (resetFalse false tau) ∧
      admissibleOracle eta (resetFalse true tau) ∧
      observedMass false tau 0 (resetFalse false tau) =
        observedMass true tau 0 (resetFalse true tau) := by
  let t := min eta (1/2)
  have p : 0 < t := lt_min he (by norm_num)
  have u : t ≤ 1/2 := min_le_right _ _
  have h : distinguishingMass t ≤ eta := by
    unfold distinguishingMass
    nlinarith [show t ≤ eta from min_le_left _ _]
  exact ⟨t,p,u,reset_legal false t eta p u h, reset_legal true t eta p u h, matching t p u⟩

private lemma total_hit (t : Bool) (v : ℝ) :
    (∑ x : Pattern, if internalPattern t x then v else 0) = 12 * v := by
  let : DecidablePred (internalPattern t) := fun x => by
    unfold internalPattern leftSide
    infer_instance
  have count : (univ.filter (internalPattern t)).card = 12 := by
    cases t <;> decide +kernel
  calc
    _ = ∑ _x ∈ univ.filter (internalPattern t), v := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by split <;> simp_all
    _ = _ := by rw [sum_const,count,nsmul_eq_mul]; norm_num

theorem sharp_margin (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2) :
    let a := 12 / (4 : ℝ)^4 * distinguishingMass tau
    (∑ x : Pattern, if internalPattern alternate x then genuineMass alternate tau 0 x else 0) = a ∧
    (∑ x : Pattern, (observedMass alternate tau 0 (resetFalse alternate tau) (x, true) -
      genuineMass alternate tau 0 x)) = a := by
  dsimp only
  have part (x : Pattern) :
      (if internalPattern alternate x then genuineMass alternate tau 0 x else 0) =
        if internalPattern alternate x then distinguishingMass tau * (1/(4:ℝ)^4) else 0 := by
    by_cases h : internalPattern alternate x
    · simp [reset_gen alternate tau ht ht',h,not_solo _ _ h]
    · simp [h]
  constructor
  · simp_rw [part]
    rw [total_hit]
    ring
  · simp_rw [accepted alternate tau ht ht']
    rw [total_hit]
    ring

end SnpOracleNoise
