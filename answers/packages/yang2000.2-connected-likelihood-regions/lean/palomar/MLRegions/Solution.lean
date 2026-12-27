import Mathlib

-- Source in MLRegions/.
-- Self-contained proofs.

/-! MLRegions/Defs.lean -/
/-!
Finite multinomial likelihood, with its zero-support convention made explicit.
`Score` is used only when `FiniteAt` holds.  A competitor violating `FiniteAt`
has extended log likelihood minus infinity.
-/
namespace MLRegionsChallenge
open scoped BigOperators
noncomputable section

universe u
variable {ι : Type u} [Fintype ι]

abbrev Vector (ι : Type u) := ι → ℝ

def Probability (p : Vector ι) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def simplex : Set (Vector ι) := {p | Probability p}

def FiniteAt (p q : Vector ι) : Prop := ∀ i, 0 < p i → 0 < q i

def Score (p q : Vector ι) : ℝ := ∑ i, p i * Real.log (q i)

def Gap (p q r : Vector ι) : ℝ := Score p q - Score p r

def mix (p q : Vector ι) (t : ℝ) : Vector ι :=
  fun i => (1 - t) * p i + t * q i

def ValidModel (M : Set (Vector ι)) : Prop := ∀ q ∈ M, Probability q

def Optimal (M : Set (Vector ι)) (p q : Vector ι) : Prop :=
  Probability p ∧ q ∈ M ∧ FiniteAt p q ∧
    ∀ r ∈ M, FiniteAt p r → Score p r ≤ Score p q

def StrictOptimal (M : Set (Vector ι)) (p q : Vector ι) : Prop :=
  Optimal M p q ∧
    ∀ r ∈ M, r ≠ q → FiniteAt p r → Score p r < Score p q

/-- All datasets with at least one finite maximizing distribution in A. -/
def Region (M A : Set (Vector ι)) : Set (Vector ι) :=
  {p | ∃ q ∈ A, Optimal M p q}

/-- Competitors in B must lose strictly. -/
def SeparatedRegion (M A B : Set (Vector ι)) : Set (Vector ι) :=
  {p | ∃ q ∈ A, Optimal M p q ∧
    ∀ r ∈ B, FiniteAt p r → Score p r < Score p q}

/-- An arbitrary global-MLE selector, not assumed continuous. -/
def SelectedRegion (A : Set (Vector ι)) (select : Vector ι → Vector ι) :
    Set (Vector ι) := {p | Probability p ∧ select p ∈ A}

/-- Data paired with a maximizing distribution in the specified set. -/
def Incidence (M A : Set (Vector ι)) : Set (Vector ι × Vector ι) :=
  {z | z.2 ∈ A ∧ Optimal M z.1 z.2}

def slide (t : ℝ) (z : Vector ι × Vector ι) : Vector ι × Vector ι :=
  (mix z.1 z.2 t, z.2)

end
end MLRegionsChallenge

/-! MLRegions/Gibbs.lean -/
namespace MLRegionsChallenge
open scoped BigOperators
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

private def coordinateGap (q r : ℝ) : ℝ :=
  r - q + q * Real.log q - q * Real.log r

private theorem coordinateGap_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 < q → 0 < r) : 0 ≤ coordinateGap q r := by
  by_cases hz : q = 0
  · simpa [coordinateGap, hz] using hr
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hrp := hs hqp
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hrp hqp)) hq
    rw [Real.log_div hrp.ne' hqp.ne'] at hlog
    have heq : q * (r / q) = r := by field_simp
    unfold coordinateGap
    nlinarith only [hlog, heq]

private theorem coordinateGap_pos (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 < q → 0 < r) (hne : q ≠ r) : 0 < coordinateGap q r := by
  by_cases hz : q = 0
  · have hrp : 0 < r := lt_of_le_of_ne hr (by simpa [hz] using hne)
    simpa [coordinateGap, hz] using hrp
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hrp := hs hqp
    have hratio : r / q ≠ 1 := by
      intro he
      have he' : r = q := (div_eq_one_iff_eq hqp.ne').mp he
      exact hne he'.symm
    have hlog := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hrp hqp) hratio) hqp
    rw [Real.log_div hrp.ne' hqp.ne'] at hlog
    have heq : q * (r / q) = r := by field_simp
    unfold coordinateGap
    nlinarith only [hlog, heq]

private theorem coordinateGap_sum (q r : Vector ι)
    (hq : Probability q) (hr : Probability r) :
    (∑ i, coordinateGap (q i) (r i)) = Score q q - Score q r := by
  simp only [coordinateGap, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hq.2, hr.2, Score]
  ring

/-- Gibbs' inequality, including zero coordinates on either side. -/
theorem self_score_max (q r : Vector ι) (hq : Probability q) (hr : Probability r)
    (hs : FiniteAt q r) : Score q r ≤ Score q q := by
  have hn : 0 ≤ ∑ i, coordinateGap (q i) (r i) :=
    Finset.sum_nonneg (fun i _ => coordinateGap_nonneg _ _ (hq.1 i) (hr.1 i) (hs i))
  rw [coordinateGap_sum q r hq hr] at hn
  linarith

theorem self_score_strict (q r : Vector ι) (hq : Probability q) (hr : Probability r)
    (hs : FiniteAt q r) (hne : q ≠ r) : Score q r < Score q q := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ r i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hn : 0 < ∑ j, coordinateGap (q j) (r j) := Finset.sum_pos'
    (fun j _ => coordinateGap_nonneg _ _ (hq.1 j) (hr.1 j) (hs j))
    ⟨i, Finset.mem_univ i, coordinateGap_pos _ _ (hq.1 i) (hr.1 i) (hs i) hi⟩
  rw [coordinateGap_sum q r hq hr] at hn
  linarith

theorem model_point_optimal {M : Set (Vector ι)} (hM : ValidModel M)
    {q : Vector ι} (hq : q ∈ M) : Optimal M q q := by
  refine ⟨hM q hq, hq, (fun _ hi => hi), ?_⟩
  intro r hr hs
  exact self_score_max q r (hM q hq) (hM r hr) hs

theorem model_point_strict {M : Set (Vector ι)} (hM : ValidModel M)
    {q : Vector ι} (hq : q ∈ M) : StrictOptimal M q q := by
  refine ⟨model_point_optimal hM hq, ?_⟩
  intro r hr hne hs
  exact self_score_strict q r (hM q hq) (hM r hr) hs (Ne.symm hne)

end
end MLRegionsChallenge

/-! MLRegions/Segment.lean -/
namespace MLRegionsChallenge
open scoped BigOperators
noncomputable section
universe u
variable {ι : Type u}

@[simp] theorem mix_zero (p q : Vector ι) : mix p q 0 = p := by
  funext i
  simp [mix]

@[simp] theorem mix_one (p q : Vector ι) : mix p q 1 = q := by
  funext i
  simp [mix]

@[simp] theorem mix_self (p : Vector ι) (t : ℝ) : mix p p t = p := by
  funext i
  simp only [mix]
  ring

variable [Fintype ι]

theorem mix_probability (p q : Vector ι) (hp : Probability p) (hq : Probability q)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : Probability (mix p q t) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i))
      (mul_nonneg ht (hq.1 i))
  · change (∑ i, ((1 - t) * p i + t * q i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
    ring

theorem score_mix (p q r : Vector ι) (t : ℝ) :
    Score (mix p q t) r = (1 - t) * Score p r + t * Score q r := by
  unfold Score mix
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem gap_mix (p q r : Vector ι) (t : ℝ) :
    Gap (mix p q t) q r = (1 - t) * Gap p q r + t * Gap q q r := by
  simp only [Gap, score_mix]
  ring

/-- As soon as t is positive, the interpolation has exactly q's support. -/
theorem mix_support (p q : Vector ι) (hp : Probability p) (hq : Probability q)
    (hpq : FiniteAt p q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (i : ι) :
    0 < mix p q t i ↔ 0 < q i := by
  constructor
  · intro hm
    by_contra hn
    have hq0 : q i = 0 := le_antisymm (le_of_not_gt hn) (hq.1 i)
    have hp0 : p i = 0 := le_antisymm
      (le_of_not_gt (fun hpi => by simpa [hq0] using hpq i hpi)) (hp.1 i)
    simp [mix, hp0, hq0] at hm
  · intro hqi
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 i)) (mul_pos ht hqi)

theorem optimal_mix {M : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (h : Optimal M p q) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Optimal M (mix p q t) q := by
  by_cases ht0 : t = 0
  · simpa [ht0] using h
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hq := hM q h.2.1
  have hs := mix_support p q h.1 hq h.2.2.1 htp ht1
  refine ⟨mix_probability p q h.1 hq ht ht1, h.2.1,
    (fun i hi => (hs i).mp hi), ?_⟩
  intro r hr hmr
  have hqr : FiniteAt q r := fun i hi => hmr i ((hs i).mpr hi)
  have hpr : FiniteAt p r := fun i hi => hqr i (h.2.2.1 i hi)
  have ha := h.2.2.2 r hr hpr
  have hb := self_score_max q r hq (hM r hr) hqr
  rw [score_mix, score_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hb ht)

/-- Moving any positive distance toward the fitted distribution removes every
    distinct maximizing distribution, even if the original fit was tied. -/
theorem optimal_mix_strict {M : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (h : Optimal M p q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    StrictOptimal M (mix p q t) q := by
  refine ⟨optimal_mix hM h (le_of_lt ht) ht1, ?_⟩
  intro r hr hne hmr
  have hq := hM q h.2.1
  have hs := mix_support p q h.1 hq h.2.2.1 ht ht1
  have hqr : FiniteAt q r := fun i hi => hmr i ((hs i).mpr hi)
  have hpr : FiniteAt p r := fun i hi => hqr i (h.2.2.1 i hi)
  have ha := h.2.2.2 r hr hpr
  have hb := self_score_strict q r hq (hM r hr) hqr (Ne.symm hne)
  rw [score_mix, score_mix]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1))
    (mul_lt_mul_of_pos_left hb ht)

theorem strict_optimum_unique {M : Set (Vector ι)} {p q r : Vector ι}
    (hq : StrictOptimal M p q) (hr : Optimal M p r) : r = q := by
  by_contra hne
  have hs := hq.2 r hr.2.1 hne hr.2.2.1
  have hw := hr.2.2.2 q hq.1.2.1 hq.1.2.2.1
  linarith

/-- Quantitative version for an epsilon-optimal initial fit.  Gap q q r is
    the literal finite KL divergence whenever FiniteAt q r holds. -/
theorem approximate_gap (p q r : Vector ι) (ε t : ℝ)
    (ht1 : t ≤ 1) (hgap : -ε ≤ Gap p q r) :
    t * Gap q q r - (1 - t) * ε ≤ Gap (mix p q t) q r := by
  rw [gap_mix]
  have hw := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr ht1)
  nlinarith only [hw]

end
end MLRegionsChallenge

/-! MLRegions/Connectivity.lean -/
namespace MLRegionsChallenge
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

omit [Fintype ι] in
theorem continuous_mix (p q : Vector ι) : Continuous (mix p q) := by
  unfold mix
  fun_prop

theorem core_subset_region {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) : A ⊆ Region M A := by
  intro q hq
  exact ⟨q, hq, model_point_optimal hM (hAM hq)⟩

theorem data_joined_fit {M A : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (hq : q ∈ A) (h : Optimal M p q) :
    JoinedIn (Region M A) p q := by
  apply JoinedIn.ofLine (continuous_mix p q).continuousOn (mix_zero p q) (mix_one p q)
  rintro z ⟨t, ht, rfl⟩
  exact ⟨q, hq, optimal_mix hM h ht.1 ht.2⟩

/-- An arbitrary path-connected set of fitted distributions has
    a path-connected attained maximum-likelihood region. -/
theorem region_path_connected {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hA : IsPathConnected A) : IsPathConnected (Region M A) := by
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  refine ⟨q₀, core_subset_region hM hAM hq₀, ?_⟩
  intro p hp
  obtain ⟨q, hq, hopt⟩ := hp
  exact ((hA.joinedIn q₀ hq₀ q hq).mono (core_subset_region hM hAM)).trans
    (data_joined_fit hM hq hopt).symm

/-- Continuous parameterizations give the needed core connectedness. -/
theorem parameterized_region_path_connected {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {M : Set (Vector ι)} (hM : ValidModel M)
    (hD : IsPathConnected D) (f : Θ → Vector ι) (hf : ContinuousOn f D)
    (hfM : ∀ θ ∈ D, f θ ∈ M) : IsPathConnected (Region M (f '' D)) := by
  apply region_path_connected hM
  · rintro q ⟨θ, hθ, rfl⟩
    exact hfM θ hθ
  · exact hD.image' hf

private theorem separated_self {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : Disjoint A B) :
    A ⊆ SeparatedRegion M A B := by
  intro q hq
  refine ⟨q, hq, model_point_optimal hM (hAM hq), ?_⟩
  intro r hr hqr
  have hne : r ≠ q := by
    intro he
    subst r
    exact Set.disjoint_left.mp hAB hq hr
  exact (model_point_strict hM (hAM hq)).2 r (hBM hr) hne hqr

private theorem separated_segment {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hBM : B ⊆ M) (hAB : Disjoint A B) {p q : Vector ι}
    (hq : q ∈ A) (hopt : Optimal M p q)
    (hstrict : ∀ r ∈ B, FiniteAt p r → Score p r < Score p q)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : mix p q t ∈ SeparatedRegion M A B := by
  by_cases ht0 : t = 0
  · simpa [ht0] using (show p ∈ SeparatedRegion M A B from ⟨q, hq, hopt, hstrict⟩)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hs := optimal_mix_strict hM hopt htp ht1
  refine ⟨q, hq, hs.1, ?_⟩
  intro r hr hmr
  have hne : r ≠ q := by
    intro he
    subst r
    exact Set.disjoint_left.mp hAB hq hr
  exact hs.2 r (hBM hr) hne hmr

/-- Strict topology-winning regions are connected when their exclusive model
    core is connected. -/
theorem separated_region_path_connected {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : Disjoint A B)
    (hA : IsPathConnected A) : IsPathConnected (SeparatedRegion M A B) := by
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  have hcore := separated_self hM hAM hBM hAB
  refine ⟨q₀, hcore hq₀, ?_⟩
  intro p hp
  obtain ⟨q, hq, hopt, hstrict⟩ := hp
  have hseg : JoinedIn (SeparatedRegion M A B) p q := by
    apply JoinedIn.ofLine (continuous_mix p q).continuousOn (mix_zero p q) (mix_one p q)
    rintro z ⟨t, ht, rfl⟩
    exact separated_segment hM hBM hAB hq hopt hstrict ht.1 ht.2
  exact ((hA.joinedIn q₀ hq₀ q hq).mono hcore).trans hseg.symm

theorem selector_at_model {M : Set (Vector ι)} (hM : ValidModel M)
    (select : Vector ι → Vector ι)
    (hselect : ∀ p, Probability p → Optimal M p (select p))
    {q : Vector ι} (hq : q ∈ M) : select q = q :=
  strict_optimum_unique (model_point_strict hM hq) (hselect q (hM q hq))

/-- The MLE selector can be discontinuous and break distribution ties arbitrarily.
    Its core-label classes still have connected inverse images. -/
theorem selected_region_path_connected {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hA : IsPathConnected A) (select : Vector ι → Vector ι)
    (hselect : ∀ p, Probability p → Optimal M p (select p)) :
    IsPathConnected (SelectedRegion A select) := by
  have hcore : A ⊆ SelectedRegion A select := by
    intro q hq
    exact ⟨hM q (hAM hq), by simpa only [selector_at_model hM select hselect (hAM hq)] using hq⟩
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  refine ⟨q₀, hcore hq₀, ?_⟩
  intro p hp
  have hopt := hselect p hp.1
  have hseg : JoinedIn (SelectedRegion A select) p (select p) := by
    apply JoinedIn.ofLine (continuous_mix p (select p)).continuousOn
      (mix_zero p (select p)) (mix_one p (select p))
    rintro z ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · simpa [ht0] using hp
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hs := optimal_mix_strict hM hopt htp ht.2
    have he := strict_optimum_unique hs (hselect _ hs.1.1)
    exact ⟨hs.1.1, by simpa only [he] using hp.2⟩
  exact ((hA.joinedIn q₀ hq₀ (select p) hp.2).mono hcore).trans hseg.symm

omit [Fintype ι] in
theorem slide_continuous : Continuous (fun z : ℝ × (Vector ι × Vector ι) =>
    slide z.1 z.2) := by
  unfold slide mix
  fun_prop

theorem slide_preserves_incidence {M A : Set (Vector ι)} (hM : ValidModel M)
    {z : Vector ι × Vector ι} (hz : z ∈ Incidence M A) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : slide t z ∈ Incidence M A :=
  ⟨hz.1, optimal_mix hM hz.2 ht ht1⟩

omit [Fintype ι] in
theorem slide_endpoints (z : Vector ι × Vector ι) :
    slide 0 z = z ∧ slide 1 z = (z.2, z.2) := by
  rcases z with ⟨p, q⟩
  simp [slide]

omit [Fintype ι] in
theorem slide_fixes_diagonal (q : Vector ι) (t : ℝ) :
    slide t (q, q) = (q, q) := by simp [slide]

/-- In the saturated model every region is exactly its chosen core.  Thus
    arbitrary disconnected cores cannot satisfy a general connectedness theorem. -/
theorem saturated_region (A : Set (Vector ι)) (hA : A ⊆ simplex) :
    Region simplex A = A := by
  ext p
  constructor
  · rintro ⟨q, hq, hp⟩
    have hvalid : ValidModel (simplex : Set (Vector ι)) := fun _ h => h
    have he : q = p := strict_optimum_unique (model_point_strict hvalid hp.1) hp
    simpa only [he] using hq
  · intro hp
    exact ⟨p, hp, model_point_optimal (fun _ h => h) (hA hp)⟩

end
end MLRegionsChallenge

namespace MLRegionsChallenge
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

theorem exclusive_region (M A B : Set (Vector ι)) :
    SeparatedRegion M A B = SeparatedRegion M (A \ B) B := by
  ext p
  constructor
  · rintro ⟨q, hq, ho, hs⟩
    exact ⟨q, ⟨hq, fun h => (lt_irrefl _ (hs q h ho.2.2.1))⟩, ho, hs⟩
  · rintro ⟨q, hq, ho, hs⟩
    exact ⟨q, hq.1, ho, hs⟩

theorem priority_connected {M A B C : Set (Vector ι)} (hM : ValidModel M)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : IsConnected C)
    (hin : C ⊆ A \ B) (hd : A \ B ⊆ closure C) :
    IsConnected (SeparatedRegion M A B) := by
  rw [exclusive_region]
  let E := A \ B
  let W := SeparatedRegion M E B
  have he : IsConnected E := hc.subset_closure hin hd
  have hsub : E ⊆ W := by
    intro q hq
    refine ⟨q, hq, model_point_optimal hM (ha hq.1), ?_⟩
    intro r hr hfin
    exact (model_point_strict hM (ha hq.1)).2 r (hb hr)
      (fun eq => hq.2 (eq ▸ hr)) hfin
  have branch : ∀ p ∈ W, ∃ D ⊆ W, E ⊆ D ∧ p ∈ D ∧ IsConnected D := by
    rintro p ⟨q, hq, ho, hs⟩
    let D := mix p q '' Set.Icc 0 1
    have hp : p ∈ D := ⟨0, ⟨le_rfl, zero_le_one⟩, mix_zero p q⟩
    have hq' : q ∈ D := ⟨1, ⟨zero_le_one, le_rfl⟩, mix_one p q⟩
    have hD : IsConnected D :=
      (isConnected_Icc zero_le_one).image _ (continuous_mix p q).continuousOn
    refine ⟨E ∪ D, Set.union_subset hsub ?_, Set.subset_union_left, Or.inr hp,
      he.union ⟨q, hq, hq'⟩ hD⟩
    rintro z ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with eq|htp
    · rw [← eq, mix_zero]
      exact ⟨q, hq, ho, hs⟩
    have hx := optimal_mix_strict hM ho htp ht.2
    exact ⟨q, hq, hx.1, fun r hr => hx.2 r (hb hr) (fun eq => hq.2 (eq ▸ hr))⟩
  refine ⟨he.1.mono hsub, isPreconnected_of_forall_pair ?_⟩
  intro p hp p' hp'
  obtain ⟨D, hdw, hed, hpd, hD⟩ := branch p hp
  obtain ⟨F, hfw, hef, hpf, hF⟩ := branch p' hp'
  obtain ⟨q, hq⟩ := he.1
  exact ⟨D ∪ F, Set.union_subset hdw hfw, Or.inl hpd, Or.inr hpf,
    (hD.union ⟨q, hed hq, hef hq⟩ hF).2⟩

def edgeLaw (a u v : ℝ) : ℝ := (1 + a*u*v)/2

def atAncestor (a b c u v w s t : ℝ) : ℝ :=
  edgeLaw (1/2) s t * edgeLaw a t u * edgeLaw b t v * edgeLaw c s w

def cherryLaw (a b c u v w : ℝ) : ℝ :=
  atAncestor a b c u v w 1 1 + atAncestor a b c u v w 1 (-1) +
  atAncestor a b c u v w (-1) 1 + atAncestor a b c u v w (-1) (-1)

def rows (f : ℝ → ℝ → ℝ) : Vector (Fin 4) := ![f 1 1, f 1 (-1), f (-1) 1, f (-1) (-1)]

def fitAB (x : ℝ) : Vector (Fin 4) :=
  ![(9+6*x)/32, (7+2*x)/32, (7-2*x)/32, (9-6*x)/32]

def fitBC (x : ℝ) : Vector (Fin 4) :=
  ![(9+6*x)/32, (7-2*x)/32, (7+2*x)/32, (9-6*x)/32]

def fitAC (x : ℝ) : Vector (Fin 4) :=
  ![(10+4*x)/32, 6/32, 6/32, (10-4*x)/32]

theorem cherry_rows (x : ℝ) :
    rows (fun r s => cherryLaw (1/2) x (1/2) r 1 s) = fitAB x ∧
    rows (fun r s => cherryLaw x (1/2) (1/2) 1 s r) = fitBC x ∧
    rows (fun r s => cherryLaw (1/2) (1/2) x r s 1) = fitAC x := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [rows, cherryLaw, atAncestor, edgeLaw, fitAB, fitBC, fitAC] <;> ring

def window : Set ℝ := Set.Icc (-(1/2)) (1/2)
def targetAB := fitAB '' window
def rivalsAB := (fitBC '' window) ∪ (fitAC '' window)
def treeModel := targetAB ∪ rivalsAB

theorem tree_valid : ValidModel treeModel := by
  rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) <;>
    obtain ⟨lo,hi⟩ := hx <;> constructor
  all_goals
    first
    | intro i; fin_cases i <;> norm_num [fitAB, fitBC, fitAC] <;> linarith
    | norm_num [Fin.sum_univ_four, fitAB, fitBC, fitAC]; ring

theorem weak_connected : IsPathConnected (Region treeModel targetAB) := by
  apply region_path_connected tree_valid Set.subset_union_left
  have hc : Continuous fitAB := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [fitAB] <;> fun_prop
  exact (convex_Icc (-(1/2 : ℝ)) (1/2)).isPathConnected
    ⟨0, by norm_num [Set.mem_Icc]⟩ |>.image hc

def contrast (p : Vector (Fin 4)) : ℝ := 2/3*(p 0-p 3) + 2/7*(p 1-p 2)

theorem score_tangent (p : Vector (Fin 4)) (hp : Probability p) (x : ℝ) (hx : x ∈ window) :
    Score p (fitAB x) - Score p (fitAB 0) ≤ x * contrast p := by
  have h : ∀ i, 0 < fitAB x i := by
    obtain ⟨lo,hi⟩ := hx
    intro i
    fin_cases i <;> norm_num [fitAB] <;> linarith
  have h0 : ∀ i, 0 < fitAB 0 i := by intro i; fin_cases i <;> norm_num [fitAB]
  have ht : Score p (fitAB x) - Score p (fitAB 0) ≤
      ∑ i, p i * (fitAB x i / fitAB 0 i - 1) := by
    unfold Score
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hlog := Real.log_le_sub_one_of_pos (div_pos (h i) (h0 i))
    rw [Real.log_div (h i).ne' (h0 i).ne'] at hlog
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hlog (hp.1 i)
  refine ht.trans_eq ?_
  norm_num [Fin.sum_univ_four, fitAB, contrast]
  ring

theorem barrier_excluded (p : Vector (Fin 4))
    (hp : p ∈ SeparatedRegion treeModel targetAB rivalsAB) : contrast p ≠ 0 := by
  obtain ⟨_, ⟨x, hx, rfl⟩, ho, hs⟩ := hp
  have hzero : fitAB 0 ∈ rivalsAB := Or.inl ⟨0, by norm_num [window],
    by funext i; fin_cases i <;> norm_num [fitAB,fitBC]⟩
  have hfin : FiniteAt p (fitAB 0) := by
    intro i _
    fin_cases i <;> norm_num [fitAB]
  have hlo := hs _ hzero hfin
  have hhi := score_tangent p ho.1 x hx
  intro he
  rw [he, mul_zero] at hhi
  linarith

theorem self_strict_AB (x : ℝ) (hx : x ∈ window) (hn : x ≠ 0) :
    fitAB x ∈ SeparatedRegion treeModel targetAB rivalsAB := by
  have ha : fitAB x ∈ targetAB := ⟨x, hx, rfl⟩
  have hm : fitAB x ∈ treeModel := Or.inl ha
  refine ⟨_, ha, model_point_optimal tree_valid hm, ?_⟩
  intro r hr hfin
  refine (model_point_strict tree_valid hm).2 r (Or.inr hr) ?_ hfin
  intro eq
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  rcases hr with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;>
    norm_num [fitAB, fitBC, fitAC] at h0 h1 h2 <;> apply hn <;> linarith

theorem strict_disconnected : ¬IsPreconnected (SeparatedRegion treeModel targetAB rivalsAB) := by
  intro hc
  have hleft := self_strict_AB (-(1/2)) (by norm_num [window]) (by norm_num)
  have hright := self_strict_AB (1/2) (by norm_num [window]) (by norm_num)
  have hcont : Continuous contrast := by unfold contrast; fun_prop
  obtain ⟨p, hp, hzero⟩ := hc.intermediate_value hleft hright hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [contrast,fitAB])
  exact barrier_excluded p hp hzero

theorem priority_by_contrasts {M A B C : Set (Vector ι)} (hM : ValidModel M)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : IsConnected C)
    (hin : C ⊆ A) (hd : A ⊆ closure C) {J : Type*} (f : J → Vector ι → ℝ)
    (positive : ∀ q ∈ C, ∀ j, 0 < f j q)
    (opposed : ∀ r ∈ B, ∃ j, f j r ≤ 0) :
    IsConnected (SeparatedRegion M A B) := by
  apply priority_connected hM ha hb hc _ (fun _ h => hd h.1)
  intro q hq
  refine ⟨hin hq, ?_⟩
  intro h
  obtain ⟨j, hj⟩ := opposed q h
  exact (positive q hq j).not_ge hj

def halfRegion (I : Set ℝ) := SeparatedRegion treeModel (fitAB '' I) rivalsAB

theorem strict_half (I : Set ℝ) (hi : IsPathConnected I)
    (hs : I ⊆ window) (hn : ∀ x ∈ I, x ≠ 0) :
    IsPathConnected (halfRegion I) := by
  have hc : Continuous fitAB := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [fitAB] <;> fun_prop
  apply separated_region_path_connected tree_valid _ Set.subset_union_right _ (hi.image hc)
  · rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, hs hx, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    obtain ⟨q, _, ho, hstrict⟩ := self_strict_AB x (hs hx) (hn x hx)
    have ha : fitAB x ∈ treeModel := Or.inl ⟨x,hs hx,rfl⟩
    have he := strict_optimum_unique (model_point_strict tree_valid ha) ho
    subst q
    exact lt_irrefl _ (hstrict _ h ho.2.2.1)

theorem split_strict :
    SeparatedRegion treeModel targetAB rivalsAB =
      halfRegion (Set.Ico (-(1/2)) 0) ∪ halfRegion (Set.Ioc 0 (1/2)) ∧
    IsPathConnected (halfRegion (Set.Ico (-(1/2)) 0)) ∧
    IsPathConnected (halfRegion (Set.Ioc 0 (1/2))) := by
  have hl : Set.Ico (-(1/2 : ℝ)) 0 ⊆ window :=
    fun _ h => ⟨h.1, h.2.le.trans (by norm_num)⟩
  have hr : Set.Ioc (0 : ℝ) (1/2) ⊆ window :=
    fun _ h => ⟨le_trans (by norm_num) h.1.le, h.2⟩
  refine ⟨?_, strict_half _ ((convex_Ico _ _).isPathConnected ⟨-1/4, by norm_num⟩)
    hl (fun _ h => h.2.ne), strict_half _ ((convex_Ioc _ _).isPathConnected ⟨1/4, by norm_num⟩)
    hr (fun _ h => h.1.ne')⟩
  ext p
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, ho, hs⟩
    rcases lt_trichotomy x 0 with h|h|h
    · exact Or.inl ⟨_, ⟨x,⟨hx.1,h⟩,rfl⟩, ho, hs⟩
    · subst x
      have hzero : fitAB 0 ∈ rivalsAB := Or.inl ⟨0, by norm_num [window],
        by funext i; fin_cases i <;> norm_num [fitAB,fitBC]⟩
      exact (lt_irrefl _ (hs _ hzero ho.2.2.1)).elim
    · exact Or.inr ⟨_, ⟨x,⟨h,hx.2⟩,rfl⟩, ho, hs⟩
  · rintro (⟨_,⟨x,hx,rfl⟩, ho, hs⟩|⟨_,⟨x,hx,rfl⟩, ho, hs⟩)
    · exact ⟨_, ⟨x,hl hx,rfl⟩, ho, hs⟩
    · exact ⟨_, ⟨x,hr hx,rfl⟩, ho, hs⟩

end
end MLRegionsChallenge

namespace MLRegionsChallenge
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

def agreement (π : ι → ℝ) (P : ι → ι → ℝ) : ℝ :=
  ∑ i, π i * ∑ k, (P i k)^2

def composeLaw (B P : ι → ι → ℝ) (i k : ι) : ℝ :=
  ∑ j, B i j * P j k

theorem agreement_decreases (π : ι → ℝ) (B P : ι → ι → ℝ)
    (hπ : ∀ i, 0 < π i) (hb : ∀ i j, 0 < B i j)
    (hs : ∀ i, ∑ j, B i j = 1) (hstat : ∀ j, ∑ i, π i * B i j = π j)
    (hne : ∃ j l k, P j k ≠ P l k) :
    agreement π (composeLaw B P) < agreement π P := by
  obtain ⟨a, b, c, hne⟩ := hne
  have hv (i k : ι) :
      (∑ j, B i j * (P j k - composeLaw B P i k)^2) =
      (∑ j, B i j * (P j k)^2) - (composeLaw B P i k)^2 := by
    let m := composeLaw B P i k
    calc
      _ = ∑ j, (B i j * (P j k)^2 - (B i j * P j k)*(2*m) + B i j * m^2) := by
        apply Finset.sum_congr rfl
        intro j _
        change B i j * (P j k - m)^2 = _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hs]
        change _ - m*(2*m) + 1*m^2 = _ - m^2
        ring
  unfold agreement
  calc
    _ < ∑ i, π i * ∑ k, ∑ j, B i j * (P j k)^2 := by
      have hi (i : ι) : (∑ k, (composeLaw B P i k)^2) < ∑ k, ∑ j, B i j * (P j k)^2 := by
        apply Finset.sum_lt_sum
        · intro k _
          apply sub_nonneg.mp
          rw [← hv]
          exact Finset.sum_nonneg (fun j _ => mul_nonneg (hb i j).le (sq_nonneg _))
        refine ⟨c, Finset.mem_univ _, sub_pos.mp ?_⟩
        rw [← hv]
        apply Finset.sum_pos' (fun j _ => mul_nonneg (hb i j).le (sq_nonneg _))
        by_cases h : P a c = composeLaw B P i c
        · have hn : P b c ≠ composeLaw B P i c := fun e => hne (h.trans e.symm)
          exact ⟨b, Finset.mem_univ _, mul_pos (hb i b) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))⟩
        exact ⟨a, Finset.mem_univ _, mul_pos (hb i a) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))⟩
      exact Finset.sum_lt_sum (fun i _ => (mul_lt_mul_of_pos_left (hi i) (hπ i)).le)
        ⟨a, Finset.mem_univ _, mul_lt_mul_of_pos_left (hi a) (hπ a)⟩
    _ = _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hstat]

end
end MLRegionsChallenge

namespace MLRegionsChallenge
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

theorem priority_paths {M A B C : Set (Vector ι)} (hM : ValidModel M)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : IsPathConnected C) (hin : C ⊆ A \ B)
    (access : ∀ q ∈ A \ B, ∃ f : ℝ → Vector ι, ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = q ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t ∈ C) :
    IsPathConnected (SeparatedRegion M A B) := by
  rw [exclusive_region]
  apply separated_region_path_connected (A := A \ B) hM (fun _ h => ha h.1) hb
    (Set.disjoint_left.mpr (fun _ h => h.2))
  obtain ⟨r,hr⟩ := hc.nonempty
  refine ⟨r, hin hr, ?_⟩
  intro q hq
  obtain ⟨f, hcont, hzero, hpos⟩ := access q hq
  have join : JoinedIn (A \ B) q (f 1) := by
    apply JoinedIn.ofLine hcont hzero rfl
    rintro z ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with e|h
    · rwa [← e, hzero]
    exact hin (hpos t ⟨h, ht.2⟩)
  exact ((hc.joinedIn r hr _ (hpos 1 ⟨zero_lt_one, le_rfl⟩)).mono hin).trans join.symm

end
end MLRegionsChallenge

namespace MLRegionsChallenge
noncomputable section

def axisSign (j : Fin 3) (i : Fin 4) : ℝ :=
  if i.val = 0 ∨ i.val = j.val + 1 then 1 else -1

def axisLaw (j : Fin 3) (x : ℝ) : Vector (Fin 4) :=
  fun i => (1 + x * axisSign j i)/4

def axisModel : Set (Vector (Fin 4)) :=
  {q | ∃ j x, x ∈ Set.Icc (-(1/4 : ℝ)) (1/4) ∧ q = axisLaw j x}

def axisMean (p : Vector (Fin 4)) (j : Fin 3) := ∑ i, p i * axisSign j i
def centerLaw : Vector (Fin 4) := fun _ => 1/4

theorem axis_rows (x : ℝ) :
    rows (fun r s => cherryLaw (1/2) (2*x) 0 r 1 s) = axisLaw 0 x ∧
    rows (fun r s => cherryLaw (1/2) (2*x) 0 1 s r) = axisLaw 1 x ∧
    rows (fun r s => cherryLaw (1/2) (2*x) 0 r s 1) = axisLaw 2 x := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [rows, cherryLaw, atAncestor, edgeLaw, axisLaw, axisSign] <;> ring

theorem axis_valid : ValidModel axisModel := by
  rintro _ ⟨j, x, ⟨lo, hi⟩, rfl⟩
  constructor
  · intro i
    unfold axisLaw axisSign
    split <;> linarith
  · fin_cases j <;> norm_num [Fin.sum_univ_four,axisLaw,axisSign] <;> ring

theorem axis_bounds (p : Vector (Fin 4)) (hp : Probability p)
    (j : Fin 3) (x : ℝ) (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) :
    Score p (axisLaw j x) - Score p centerLaw ≤ x * axisMean p j ∧
    x * axisMean p j - x^2 ≤ (1-x^2)*(Score p (axisLaw j x) - Score p centerLaw) := by
  obtain ⟨lo, hi⟩ := hx
  have hpos (i) : 0 < axisLaw j x i := by
    unfold axisLaw axisSign
    split <;> linarith
  have h0 (i) : 0 < centerLaw i := by norm_num [centerLaw]
  have h1 : 0 < 1-x^2 := by nlinarith
  unfold Score axisMean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have hl := Real.log_le_sub_one_of_pos (div_pos (hpos i) (h0 i))
    rw [Real.log_div (hpos i).ne' (h0 i).ne'] at hl
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left hl (hp.1 i)).trans_eq ?_
    unfold centerLaw axisLaw
    ring
  · have hh : x^2 = ∑ i, p i*x^2 := by rw [← Finset.sum_mul,hp.2,one_mul]
    conv_lhs => rhs; rw [hh]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hl := Real.log_le_sub_one_of_pos (div_pos (h0 i) (hpos i))
    rw [Real.log_div (h0 i).ne' (hpos i).ne'] at hl
    have he : (1-x^2)*(centerLaw i / axisLaw j x i - 1) =
        x^2 - x * axisSign j i := by
      have ht := hpos i
      field_simp
      unfold axisLaw centerLaw axisSign
      split <;> ring
    have hw := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl h1.le) (hp.1 i)
    rw [he] at hw
    linarith only [hw]

theorem axis_zero {p : Vector (Fin 4)} {j : Fin 3} {x : ℝ}
    (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) (ho : Optimal axisModel p (axisLaw j x))
    (hz : axisMean p j = 0) : p = centerLaw := by
  have hu := (axis_bounds p ho.1 j x hx).1
  rw [hz, mul_zero] at hu
  have van (k : Fin 3) : axisMean p k = 0 := by
    have hl : axisMean p k ∈ Set.Icc (-1 : ℝ) 1 := by
      have hsum := ho.1.2
      have hpn := ho.1.1
      simp only [Fin.sum_univ_four] at hsum
      fin_cases k <;> norm_num [axisMean, Fin.sum_univ_four,axisSign] <;>
        constructor <;> linarith [hpn 0,hpn 1,hpn 2,hpn 3]
    let t := axisMean p k / 4
    have ht : t ∈ Set.Icc (-(1/4 : ℝ)) (1/4) := by
      constructor <;> unfold t <;> linarith [hl.1,hl.2]
    have hf : FiniteAt p (axisLaw k t) := by
      intro i _
      unfold axisLaw axisSign
      split <;> linarith [ht.1,ht.2]
    have hm := ho.2.2.2 _ (show axisLaw k t ∈ axisModel from ⟨k,t,ht,rfl⟩) hf
    have hb := (axis_bounds p ho.1 k t ht).2
    have hn : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    have hw := hb.trans (mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [hu,hm]))
    unfold t at hw
    nlinarith only [hw]
  have h0 := van 0
  have h1 := van 1
  have h2 := van 2
  have h3 := ho.1.2
  norm_num [axisMean, Fin.sum_univ_four,axisSign] at h0 h1 h2 h3
  funext i
  fin_cases i <;> norm_num [centerLaw] <;> linarith

def labelCell (label : Vector (Fin 4) → Fin 3) (j : Fin 3) :=
  {p : Vector (Fin 4) | Probability p ∧ label p = j}

def choosesFit (label : Vector (Fin 4) → Fin 3) : Prop :=
  ∀ p, Probability p → ∃ x ∈ Set.Icc (-(1/4 : ℝ)) (1/4),
    Optimal axisModel p (axisLaw (label p) x)

theorem axis_label {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (x : ℝ) (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) (hn : x ≠ 0) :
    axisLaw j x ∈ labelCell label j := by
  have hm : axisLaw j x ∈ axisModel := ⟨j,x,hx,rfl⟩
  have hp := axis_valid _ hm
  refine ⟨hp, ?_⟩
  obtain ⟨y, _, ho⟩ := hs _ hp
  have eq := strict_optimum_unique (model_point_strict axis_valid hm) ho
  generalize label (axisLaw j x) = k at *
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  have h2 := congrFun eq 2
  fin_cases j <;> fin_cases k <;> first | rfl | exfalso
  all_goals
    apply hn
    norm_num [axisLaw,axisSign] at h0 h1 h2
    linarith

theorem connected_forces_center {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (hc : IsPreconnected (labelCell label j)) :
    label centerLaw = j := by
  have hn := axis_label hs j (-(1/4)) (by norm_num) (by norm_num)
  have hp := axis_label hs j (1/4) (by norm_num) (by norm_num)
  have hf : Continuous (fun p => axisMean p j) := by unfold axisMean; fun_prop
  have hmean (t : ℝ) : axisMean (axisLaw j t) j = t := by
    fin_cases j <;> norm_num [axisMean, Fin.sum_univ_four,axisLaw,axisSign] <;> ring
  obtain ⟨p, ⟨hprob, hlabel⟩, hz⟩ := hc.intermediate_value hn hp hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp only [hmean]; norm_num)
  obtain ⟨x,hx,ho⟩ := hs p hprob
  rw [hlabel] at ho
  rw [← axis_zero hx ho hz, hlabel]

theorem arbitrary_partition {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (hne : label centerLaw ≠ j) : ¬ IsPreconnected (labelCell label j) :=
  fun h => hne (connected_forces_center hs j h)

end
end MLRegionsChallenge

/-! MLRegions/FiniteGenerator.lean -/
/-!
The generator uses independent finite random choices followed
by any fixed deterministic observation map. A rooted finite-state Markov tree
has this form by pre-sampling the root and each edge's response to each possible
parent state. The observation map evaluates these responses down the tree.
-/
namespace MLRegionsChallenge
open scoped BigOperators
noncomputable section
universe u v w
variable {E : Type u} {G : Type v} {O : Type w}
  [Fintype E] [Fintype G] [Fintype O]

def productDomain : Set (E → G → ℝ) := {θ | ∀ e, Probability (θ e)}

def emitted (observe : (E → G) → O) (θ : E → G → ℝ) : O → ℝ := by
  classical
  exact fun o => ∑ a : E → G, if observe a = o then ∏ e, θ e (a e) else 0

theorem emitted_probability (observe : (E → G) → O) (θ : E → G → ℝ)
    (hθ : θ ∈ productDomain) : Probability (emitted observe θ) := by
  classical
  constructor
  · intro o
    unfold emitted
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => (hθ e).1 (a e))
    · exact le_rfl
  · unfold emitted
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Fintype.prod_sum]
    simp only [show ∀ e, (∑ g, θ e g) = 1 from fun e => (hθ e).2,
      Finset.prod_const_one]

omit [Fintype O] in
theorem emitted_continuous (observe : (E → G) → O) : Continuous (emitted observe) := by
  classical
  unfold emitted
  apply continuous_pi
  intro o
  apply continuous_finsetSum
  intro a _
  by_cases ha : observe a = o <;> simp only [ha, ↓reduceIte] <;> fun_prop

omit [Fintype E] in
theorem productDomain_path_connected [Nonempty G] :
    IsPathConnected (productDomain : Set (E → G → ℝ)) := by
  classical
  let g₀ : G := Classical.choice inferInstance
  let θ₀ : E → G → ℝ := fun _ g => if g = g₀ then 1 else 0
  have h₀ : θ₀ ∈ productDomain := by
    intro e
    constructor
    · intro g
      dsimp only [θ₀]
      split_ifs <;> norm_num
    · simp [θ₀]
  refine ⟨θ₀, h₀, ?_⟩
  intro θ hθ
  let f : ℝ → E → G → ℝ := fun t e => mix (θ₀ e) (θ e) t
  have hf : Continuous f := by
    apply continuous_pi
    intro e
    apply continuous_pi
    intro g
    simp only [f, mix]
    fun_prop
  apply JoinedIn.ofLine hf.continuousOn
    (by funext e g; simp [f]) (by funext e g; simp [f])
  rintro z ⟨t, ht, rfl⟩ e
  exact mix_probability (θ₀ e) (θ e) (h₀ e) (hθ e) ht.1 ht.2

/-- Every topology represented by a finite generator has a connected ML region
    against an arbitrary larger model, without assuming parameter identifiability. -/
theorem finite_generator_region [Nonempty G] (observe : (E → G) → O)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : emitted observe '' productDomain ⊆ M) :
    IsPathConnected (Region M (emitted observe '' productDomain)) := by
  apply region_path_connected hM hsub
  exact productDomain_path_connected.image (emitted_continuous observe)

/-- A restricted family such as a clock or continuous-time model needs only a
    path-connected parameter domain and continuous normalized random-choice laws. -/
theorem restricted_generator_region {Θ : Type*} [TopologicalSpace Θ]
    (observe : (E → G) → O) {D : Set Θ} (hD : IsPathConnected D)
    (parameters : Θ → E → G → ℝ) (hpar : ContinuousOn parameters D)
    (_hnorm : ∀ θ ∈ D, parameters θ ∈ productDomain)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : ∀ θ ∈ D, emitted observe (parameters θ) ∈ M) :
    IsPathConnected (Region M ((emitted observe ∘ parameters) '' D)) := by
  apply parameterized_region_path_connected hM hD (emitted observe ∘ parameters)
    ((emitted_continuous observe).continuousOn.comp hpar
      (fun θ hθ => Set.mem_univ _))
  exact hsub

end
end MLRegionsChallenge
