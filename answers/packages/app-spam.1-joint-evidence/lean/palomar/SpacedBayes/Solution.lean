import Mathlib

set_option autoImplicit false

namespace SpacedBayesChallenge

/-- The finite placement parameter can be a tree edge, or an edge and length grid point. -/
structure Model (E O : Type*) [Fintype E] [Fintype O] where
  prior : E → ℚ
  law : E → O → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  law_nonneg : ∀ e o, 0 ≤ law e o
  prior_normalized : (∑ e, prior e) = 1
  law_normalized : ∀ e, (∑ o, law e o) = 1

variable {E O : Type*} [Fintype E] [Fintype O]

def joint (m : Model E O) (e : E) (o : O) : ℚ := m.prior e * m.law e o

def evidence (m : Model E O) (o : O) : ℚ := ∑ e, joint m e o

def posterior (m : Model E O) (e : E) (o : O) : ℚ :=
  joint m e o / evidence m o

/-- For a two-edge model the overlap is twice the equal-prior Bayes error. -/
def overlap {X : Type*} [Fintype X] (p q : X → ℚ) : ℚ :=
  ∑ x, min (p x) (q x)

/-- One trial has no hit, a retained matching hit, or a retained mismatch. -/
def noHit (s : ℚ) : ℚ := 1 - s
def hitMatch (s p : ℚ) : ℚ := s * (1-p)
def hitMismatch (s p : ℚ) : ℚ := s * p

def sample0 : Fin 3 → ℚ := fun i =>
  if i = 0 then 3/4 else if i = 1 then 3/16 else 1/16

def sample1 : Fin 3 → ℚ := fun i =>
  if i = 0 then 1/4 else if i = 1 then 3/8 else 3/8

def pairOverlap : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    min (sample0 i * sample0 j) (sample1 i * sample1 j)

def countOverlap : ℚ :=
  min (9/16) (1/16) + min (3/8) (3/8) + min (1/16) (9/16)

/-- Distance-only fibres correspond to no hit, fraction zero, fraction one, fraction 1/2. -/
def distanceOverlap : ℚ :=
  min (9/16) (1/16) + min (81/256) (84/256) +
    min (25/256) (84/256) + min (6/256) (72/256)

def retained (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, N x

def differences (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, x * N x

def binMass (p : ℚ) (d x : ℕ) := (d.choose x : ℚ)*p^x*(1-p)^(d-x)

def histFactor (s p : ℚ) (d B : ℕ) (A : Finset ℕ) (M Q : ℕ) :=
  (1-s*(∑ x ∈ A, binMass p d x))^(B-M) * s^M * p^Q * (1-p)^(d*M-Q)

def smoothWeight (N b : E → ℚ) (e : E) := (N e+b e)/(∑ g, (N g+b g))

def lowerMass (H score : E → ℚ) (e : E) :=
  ∑ g ∈ Finset.univ.filter (fun g => score g ≤ score e), H g

def leaveP (H b : E → ℚ) (e : E) :=
  lowerMass H (fun g => H g+b g) e / ∑ g, H g

def queryP (N b : E → ℚ) (e : E) :=
  (1 + ∑ g ∈ Finset.univ.filter (fun g => N g+b g ≤ N e+b e+1), N g) /
    (1 + ∑ g, N g)

def heldOut [DecidableEq E] (H : E → ℚ) (e g : E) := H g - if g=e then 1 else 0

def excluded [DecidableEq E] (H b : E → ℚ) (δ : ℚ) :=
  Finset.univ.filter (fun e => queryP (heldOut H e) b e ≤ δ)

def hits (x y : Fin 3) : Fin 3 :=
  if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 1 else 2)

def mismatches (x y : Fin 3) : Fin 3 :=
  if x = 2 then (if y = 2 then 2 else 1) else (if y = 2 then 1 else 0)

def rate (x y : Fin 3) : Fin 4 :=
  if hits x y = 0 then 0 else if mismatches x y = 0 then 1
  else if mismatches x y = hits x y then 2 else 3

def grouped {X : Type} [DecidableEq X] (f : Fin 3 → Fin 3 → X)
    (p : Fin 3 → ℚ) (z : X) : ℚ :=
  ∑ x, ∑ y, if f x y = z then p x * p y else 0

def labelMass (a : O → E) (μ : O → ℚ) (e : E) [DecidableEq E] : ℚ :=
  ∑ o ∈ Finset.univ.filter (fun o => a o = e), μ o

variable {E O : Type*} [Fintype E] [Fintype O]

theorem joint_nonneg (m : Model E O) (e : E) (o : O) :
    0 ≤ joint m e o := by
  exact mul_nonneg (m.prior_nonneg e) (m.law_nonneg e o)

theorem evidence_nonneg (m : Model E O) (o : O) :
    0 ≤ evidence m o := by
  unfold evidence
  exact Finset.sum_nonneg (fun e _ => joint_nonneg m e o)

theorem joint_factor (m : Model E O) (e : E) (o : O) :
    joint m e o = m.prior e * m.law e o := by
  rfl

theorem posterior_times_evidence (m : Model E O) (e : E) (o : O)
    (h : evidence m o ≠ 0) :
    posterior m e o * evidence m o = joint m e o := by
  unfold posterior
  field_simp [h]

theorem posterior_nonneg (m : Model E O) (e : E) (o : O)
    (h : 0 < evidence m o) :
    0 ≤ posterior m e o := by
  exact div_nonneg (joint_nonneg m e o) h.le

theorem posterior_normalized (m : Model E O) (o : O)
    (h : evidence m o ≠ 0) :
    (∑ e, posterior m e o) = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self h

theorem full_joint_normalized (m : Model E O) :
    (∑ o, evidence m o) = 1 := by
  calc
    (∑ o, evidence m o) = ∑ e, (∑ o, joint m e o) := by
      unfold evidence
      rw [Finset.sum_comm]
    _ = ∑ e, m.prior e := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [joint, ← Finset.mul_sum, m.law_normalized, mul_one]
    _ = 1 := m.prior_normalized

/-- Calibration on any finite fibre where the reported posterior is constant. -/
theorem posterior_fibre_calibration (m : Model E O) (e : E) (r : ℚ)
    (s : Finset O) (h : ∀ o ∈ s, evidence m o ≠ 0 ∧ posterior m e o = r) :
    (∑ o ∈ s, joint m e o) = r * (∑ o ∈ s, evidence m o) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  rcases h o ho with ⟨hz,hr⟩
  have hh := posterior_times_evidence m e o hz
  rw [hr] at hh
  exact hh.symm

/-- Conditional posterior mass at least 1-δ gives conditional error <=δ. -/
theorem credible_miss_bound (mass delta : ℚ)
    (h : 1 - delta ≤ mass) : 1 - mass ≤ delta := by
  linarith

/-- The familiar two-edge data-processing inequality for arbitrary grouped outcomes. -/
theorem sum_min_le_min_sums {X : Type*} (s : Finset X) (f g : X → ℚ) :
    (∑ x ∈ s, min (f x) (g x)) ≤
      min (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  apply le_min
  · exact Finset.sum_le_sum (fun x hx => min_le_left _ _)
  · exact Finset.sum_le_sum (fun x hx => min_le_right _ _)

/-- Combining two disjoint subfibres cannot improve the Bayes overlap. -/
theorem min_add_bound (a b c d : ℚ) :
    min a b + min c d ≤ min (a+c) (b+d) := by
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · exact add_le_add (min_le_right _ _) (min_le_right _ _)

theorem seed_three_outcomes_normalized (s p : ℚ) :
    noHit s + hitMatch s p + hitMismatch s p = 1 := by
  unfold noHit hitMatch hitMismatch
  ring

theorem seed_three_outcomes_nonneg (s p : ℚ)
    (hs : 0 ≤ s ∧ s ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ noHit s ∧ 0 ≤ hitMatch s p ∧ 0 ≤ hitMismatch s p := by
  unfold noHit hitMatch hitMismatch
  constructor
  · linarith [hs.2]
  constructor
  · exact mul_nonneg hs.1 (sub_nonneg.mpr hp.2)
  · exact mul_nonneg hs.1 hp.1

/-- One-position filtered count-and-mismatch likelihood factorization. -/
theorem seed_factorization (s p : ℚ) (absent matchingSites mismatches : ℕ) :
    noHit s ^ absent * hitMatch s p ^ matchingSites *
      hitMismatch s p ^ mismatches =
    (1-s)^absent * s^(matchingSites+mismatches) *
      p^mismatches * (1-p)^matchingSites := by
  simp only [noHit,hitMatch,hitMismatch, mul_pow, pow_add]
  ring

theorem witness_single_law0 :
    sample0 0 = 3/4 ∧ sample0 1 = 3/16 ∧ sample0 2 = 1/16 := by
  norm_num [sample0]

theorem witness_single_law1 :
    sample1 0 = 1/4 ∧ sample1 1 = 3/8 ∧ sample1 2 = 3/8 := by
  norm_num [sample1]

theorem witness_pair_overlap : pairOverlap = 13/32 := by
  norm_num [pairOverlap, sample0, sample1, Fin.sum_univ_succ]

theorem witness_count_overlap : countOverlap = 1/2 := by
  norm_num [countOverlap]

theorem witness_distance_overlap : distanceOverlap = 1/2 := by
  norm_num [distanceOverlap]

theorem witness_strict_improvement :
    pairOverlap / 2 < countOverlap / 2 ∧
      pairOverlap / 2 < distanceOverlap / 2 := by
  rw [witness_pair_overlap, witness_count_overlap, witness_distance_overlap]
  norm_num

/-- Filtering can erase seed/mismatch identifiability. -/
theorem selected_zero_ambiguity :
    (1/5 : ℚ) * (1 - 1/4) = (3/10) * (1 - 1/2) := by
  norm_num

/-- Two equal-mismatch but different substitution categories reverse preferences. -/
theorem identity_categories_distinguish :
    ((1/2 : ℚ) * (1/2)) / ((1/2)*(1/2)+(1/2)*(1/4)) = 2/3 ∧
    ((1/2 : ℚ) * (1/4)) / ((1/2)*(1/4)+(1/2)*(1/2)) = 1/3 := by
  norm_num

/-- Treating a derived mismatch count as independent of the hit event fails. -/
theorem independent_double_count_counterexample :
    (1/2 : ℚ) ≠ (1/2)*(3/4) := by
  norm_num

theorem histogram_factorization (s p : ℚ) (d B : ℕ) (A : Finset ℕ) (N : ℕ → ℕ)
    (ha : ∀ x ∈ A, x ≤ d) :
    (1-s*(∑ x ∈ A, binMass p d x))^(B-retained A N) *
      (∏ x ∈ A, (s * binMass p d x)^(N x)) =
    (∏ x ∈ A, (d.choose x : ℚ)^(N x)) *
      histFactor s p d B A (retained A N) (differences A N) := by
  have e : d*retained A N - differences A N = ∑ x ∈ A, (d-x)*N x := by
    have h : d*retained A N = (∑ x ∈ A, (d-x)*N x) + differences A N := by
      unfold retained differences
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [←add_mul,Nat.sub_add_cancel (ha x hx)]
    omega
  unfold histFactor
  rw [e]
  simp only [binMass,retained,differences,mul_pow,←pow_mul,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem credible_coverage (m : Model E O) (C : O → Finset E) (δ : ℚ)
    (hc : ∀ o, 0 < evidence m o → 1-δ ≤ ∑ e ∈ C o, posterior m e o) :
    1-δ ≤ ∑ o, ∑ e ∈ C o, joint m e o := by
  calc
    _ = (1-δ) * (∑ o, evidence m o) := by rw [full_joint_normalized,mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o _
      rcases (evidence_nonneg m o).eq_or_lt with h|h
      · rw [←h,mul_zero]
        exact Finset.sum_nonneg (fun e _ => joint_nonneg _ _ _)
      have g := mul_le_mul_of_nonneg_right (hc o h) h.le
      rw [Finset.sum_mul] at g
      simpa only [posterior_times_evidence m _ o h.ne'] using g

theorem decision_fibre {A B : Type*} (J : A → B → ℚ) (F : Finset B) (a : A) (pick : B → A)
    (h : ∀ o ∈ F, ∀ e, J e o ≤ J (pick o) o) :
    (∑ o ∈ F, J a o) ≤ ∑ o ∈ F, J (pick o) o ∧
    ((∑ o ∈ F, J a o) = ∑ o ∈ F, J (pick o) o ↔ ∀ o ∈ F, ∀ e, J e o ≤ J a o) := by
  have g := fun o ho => h o ho a
  refine ⟨Finset.sum_le_sum g,?_⟩
  rw [Finset.sum_eq_sum_iff_of_le g]
  exact ⟨fun hh o ho e => (h o ho e).trans (hh o ho).ge,
    fun hh o ho => le_antisymm (g o ho) (hh o ho _)⟩

theorem smoothing_normalized (N b : E → ℚ) (hp : 0 < ∑ g, (N g+b g)) :
    (∑ e, smoothWeight N b e) = 1 := by
  unfold smoothWeight
  rw [←Finset.sum_div,div_self hp.ne']

theorem smoothing_error (P U : E → ℚ) (hu : ∀ e, 0 ≤ U e) (hp : 0 < ∑ e, U e) :
    (∑ e, |P e - (∑ g, P g)*(U e / ∑ g, U g)|) ≤ 2 * ∑ e, |P e - U e| := by
  have hh : (∑ e, U e / ∑ g, U g) = 1 := by rw [←Finset.sum_div,div_self hp.ne']
  have hi := Finset.abs_sum_le_sum_abs (fun e => P e - U e) Finset.univ
  rw [Finset.sum_sub_distrib] at hi
  calc
    _ ≤ ∑ e, (|P e-U e| + |(∑ g, P g)-(∑ g, U g)| * (U e / ∑ g, U g)) := by
      apply Finset.sum_le_sum
      intro e _
      have g : 0 ≤ U e / ∑ g, U g := div_nonneg (hu e) hp.le
      conv_rhs => rhs; rw [←abs_of_nonneg g, ←abs_mul]
      apply le_trans _ (abs_sub _ _)
      apply le_of_eq
      congr 1
      field_simp; ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,hh,mul_one]
      linarith only [hi]

theorem rank_identity [DecidableEq E] (H b : E → ℚ) (e : E) :
    queryP (heldOut H e) b e = leaveP H b e := by
  have e1 : ∀ g, heldOut H e g + b g ≤ heldOut H e e + b e + 1 ↔ H g+b g ≤ H e+b e := by
    intro g
    by_cases he : g=e
    · subst g; simp
    · simp only [heldOut,ite_eq_right he,ite_true]; constructor <;> intro h <;> linarith
  unfold queryP leaveP lowerMass
  simp only [e1]
  let F := Finset.univ.filter (fun g => H g+b g ≤ H e+b e)
  have he : e ∈ F := by simp [F]
  have u (s : Finset E) (hs : e ∈ s) : 1 + ∑ g ∈ s, heldOut H e g = ∑ g ∈ s, H g := by
    simp [heldOut,Finset.sum_sub_distrib,hs]
  rw [u _ he, u _ (Finset.mem_univ e)]

theorem rank_coverage [DecidableEq E] (H b : E → ℚ) (δ : ℚ)
    (hu : ∀ e, 0 ≤ H e) (hs : 0 < ∑ e, H e) (hd : 0 ≤ δ) :
    (∑ e ∈ excluded H b δ, H e) ≤ δ * ∑ e, H e := by
  by_cases hx : (excluded H b δ).Nonempty
  · obtain ⟨e,he,hm⟩ := Finset.exists_max_image _ (fun a => H a+b a) hx
    have hr := (Finset.mem_filter.mp he).2
    rw [rank_identity,leaveP, div_le_iff₀ hs] at hr
    apply le_trans _ hr
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm g hg⟩) (fun g _ _ => hu g)
  rw [Finset.not_nonempty_iff_eq_empty.mp hx,Finset.sum_empty]
  exact mul_nonneg hd hs.le

theorem rule_excess (P U : E → O → ℚ) (a pick : O → E)
    (hu : ∀ o e, U e o ≤ U (pick o) o) :
    (∑ o, P (a o) o) - (∑ o, P (pick o) o) ≤ ∑ o, ∑ e, |P e o - U e o| := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro o _
  by_cases he : a o = pick o
  · rw [he,sub_self]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h : (∑ e ∈ ({a o, pick o} : Finset E), |P e o - U e o|) ≤
      ∑ e, |P e o - U e o| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_pair he] at h
  linarith only [h,hu o (a o),le_abs_self (P (a o) o-U (a o) o),
    neg_le_abs (P (pick o) o-U (pick o) o)]

theorem set_coverage_error (m : Model E O) (w : E → O → ℚ) (C : O → Finset E) (δ : ℚ)
    (hc : ∀ o, 1-δ ≤ ∑ e ∈ C o, w e o) :
    1-δ - (∑ o, ∑ e, |joint m e o - evidence m o * w e o|) ≤
      ∑ o, ∑ e ∈ C o, joint m e o := by
  rw [sub_le_iff_le_add]
  calc
    _ = ∑ o, evidence m o * (1-δ) := by rw [←Finset.sum_mul,full_joint_normalized,one_mul]
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro o _
      apply le_trans (mul_le_mul_of_nonneg_left (hc o) (evidence_nonneg m o))
      rw [Finset.mul_sum,← sub_le_iff_le_add',← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (C o))
        (fun e _ _ => abs_nonneg (joint m e o - evidence m o * w e o)))
      apply Finset.sum_le_sum
      intro e _
      rw [abs_sub_comm]
      exact le_abs_self _

theorem prefix_minimal (w : E → ℚ) (τ target : ℚ) (ht : 0 ≤ τ) (k : ℕ)
    (h : (k:ℚ)*τ + (∑ e, max (w e-τ) 0) < target)
    (D : Finset E) (hd : D.card ≤ k) : (∑ e ∈ D, w e) < target := by
  apply lt_of_le_of_lt _ h
  calc
    _ ≤ ∑ e ∈ D, (τ + max (w e-τ) 0) := by
      apply Finset.sum_le_sum
      intro e _
      linarith [le_max_left (w e-τ) (0:ℚ)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ht)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
          (fun _ _ _ => le_max_right _ _))

theorem witness_counts : overlap (grouped hits sample0) (grouped hits sample1) =
    countOverlap := by
  norm_num [overlap,grouped,hits,sample0,sample1,Fin.sum_univ_succ,countOverlap]

theorem witness_rates : overlap (grouped rate sample0) (grouped rate sample1) =
    distanceOverlap := by
  norm_num [overlap,grouped,rate,hits,mismatches,sample0,sample1,Fin.sum_univ_succ,distanceOverlap]

theorem witness_combined :
    overlap (grouped (fun x y => (hits x y, mismatches x y)) sample0)
      (grouped (fun x y => (hits x y, mismatches x y)) sample1) = pairOverlap := by
  norm_num [overlap,Fintype.sum_prod_type,grouped,hits,mismatches,sample0,sample1,
    Fin.sum_univ_succ,pairOverlap]

theorem exchangeable_coverage [DecidableEq E] (a : O → E) (μ : O → ℚ) (H b : E → ℚ)
    (δ : ℚ) (hu : ∀ e, 0 ≤ H e) (hs : 0 < ∑ e, H e) (hd : 0 ≤ δ)
    (hm : ∀ e, labelMass a μ e = H e / (∑ g, H g)) :
    (∑ o ∈ Finset.univ.filter (fun o => queryP (heldOut H (a o)) b (a o) ≤ δ), μ o) ≤ δ := by
  have hh : (∑ e ∈ excluded H b δ, labelMass a μ e) ≤ δ := by
    simp only [hm,←Finset.sum_div]
    exact (div_le_iff₀ hs).mpr (rank_coverage H b δ hu hs hd)
  simp only [labelMass,Finset.sum_filter] at hh
  rw [Finset.sum_comm] at hh
  simpa [Finset.sum_filter,excluded] using hh

theorem exchangeable_labels [DecidableEq E] {I : Type*} [Fintype I]
    (a : I → O → E) (i : I) (μ : O → ℚ) (H : E → ℚ)
    (norm : ∑ o, μ o = 1) (size : ∑ e, H e = (Fintype.card I : ℚ))
    (counts : ∀ o e, (∑ j, if a j o = e then (1:ℚ) else 0) = H e)
    (symm : ∀ j e, labelMass (a j) μ e = labelMass (a i) μ e) (e : E) :
    labelMass (a i) μ e = H e / (∑ g, H g) := by
  have hn : Nonempty I := ⟨i⟩
  have pos : 0 < (Fintype.card I : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [size,eq_div_iff pos.ne']
  calc
    _ = ∑ j, labelMass (a j) μ e := by simp [symm, mul_comm]
    _ = ∑ o, (∑ j, if a j o = e then (1:ℚ) else 0) * μ o := by
      simp only [labelMass,Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
    _ = H e := by simp only [counts,←Finset.mul_sum,norm,mul_one]

end SpacedBayesChallenge
