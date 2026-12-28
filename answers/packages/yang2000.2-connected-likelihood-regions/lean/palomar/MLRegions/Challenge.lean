import Mathlib

-- Source in MLRegions/.
-- The target declarations specify the required types.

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
  sorry

theorem self_score_strict (q r : Vector ι) (hq : Probability q) (hr : Probability r)
    (hs : FiniteAt q r) (hne : q ≠ r) : Score q r < Score q q := by
  sorry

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
  sorry

/-- Moving any positive distance toward the fitted distribution removes every
    distinct maximizing distribution, even if the original fit was tied. -/
theorem optimal_mix_strict {M : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (h : Optimal M p q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    StrictOptimal M (mix p q t) q := by
  sorry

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
  sorry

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
  sorry

/-- Continuous parameterizations give the needed core connectedness. -/
theorem parameterized_region_path_connected {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {M : Set (Vector ι)} (hM : ValidModel M)
    (hD : IsPathConnected D) (f : Θ → Vector ι) (hf : ContinuousOn f D)
    (hfM : ∀ θ ∈ D, f θ ∈ M) : IsPathConnected (Region M (f '' D)) := by
  sorry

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
  sorry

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
  sorry

omit [Fintype ι] in
theorem slide_continuous : Continuous (fun z : ℝ × (Vector ι × Vector ι) =>
    slide z.1 z.2) := by
  sorry

theorem slide_preserves_incidence {M A : Set (Vector ι)} (hM : ValidModel M)
    {z : Vector ι × Vector ι} (hz : z ∈ Incidence M A) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : slide t z ∈ Incidence M A := by
  sorry

omit [Fintype ι] in
theorem slide_endpoints (z : Vector ι × Vector ι) :
    slide 0 z = z ∧ slide 1 z = (z.2, z.2) := by
  sorry

omit [Fintype ι] in
theorem slide_fixes_diagonal (q : Vector ι) (t : ℝ) :
    slide t (q, q) = (q, q) := by
  sorry

/-- In the saturated model every region is exactly its chosen core.  Thus
    arbitrary disconnected cores cannot satisfy a general connectedness theorem. -/
theorem saturated_region (A : Set (Vector ι)) (hA : A ⊆ simplex) :
    Region simplex A = A := by
  sorry

end
end MLRegionsChallenge

namespace MLRegionsChallenge
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

theorem exclusive_region (M A B : Set (Vector ι)) :
    SeparatedRegion M A B = SeparatedRegion M (A \ B) B := by
  sorry

theorem priority_connected {M A B C : Set (Vector ι)} (hM : ValidModel M)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : IsConnected C)
    (hin : C ⊆ A \ B) (hd : A \ B ⊆ closure C) :
    IsConnected (SeparatedRegion M A B) := by
  sorry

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
  sorry

def window : Set ℝ := Set.Icc (-(1/2)) (1/2)
def targetAB := fitAB '' window
def rivalsAB := (fitBC '' window) ∪ (fitAC '' window)
def treeModel := targetAB ∪ rivalsAB

theorem tree_valid : ValidModel treeModel := by
  sorry

theorem weak_connected : IsPathConnected (Region treeModel targetAB) := by
  sorry

def contrast (p : Vector (Fin 4)) : ℝ := 2/3*(p 0-p 3) + 2/7*(p 1-p 2)

theorem score_tangent (p : Vector (Fin 4)) (hp : Probability p) (x : ℝ) (hx : x ∈ window) :
    Score p (fitAB x) - Score p (fitAB 0) ≤ x * contrast p := by
  sorry

theorem barrier_excluded (p : Vector (Fin 4))
    (hp : p ∈ SeparatedRegion treeModel targetAB rivalsAB) : contrast p ≠ 0 := by
  sorry

theorem self_strict_AB (x : ℝ) (hx : x ∈ window) (hn : x ≠ 0) :
    fitAB x ∈ SeparatedRegion treeModel targetAB rivalsAB := by
  sorry

theorem strict_disconnected : ¬IsPreconnected (SeparatedRegion treeModel targetAB rivalsAB) := by
  sorry

theorem priority_by_contrasts {M A B C : Set (Vector ι)} (hM : ValidModel M)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : IsConnected C)
    (hin : C ⊆ A) (hd : A ⊆ closure C) {J : Type*} (f : J → Vector ι → ℝ)
    (positive : ∀ q ∈ C, ∀ j, 0 < f j q)
    (opposed : ∀ r ∈ B, ∃ j, f j r ≤ 0) :
    IsConnected (SeparatedRegion M A B) := by
  sorry

def halfRegion (I : Set ℝ) := SeparatedRegion treeModel (fitAB '' I) rivalsAB

theorem strict_half (I : Set ℝ) (hi : IsPathConnected I)
    (hs : I ⊆ window) (hn : ∀ x ∈ I, x ≠ 0) :
    IsPathConnected (halfRegion I) := by
  sorry

theorem split_strict :
    SeparatedRegion treeModel targetAB rivalsAB =
      halfRegion (Set.Ico (-(1/2)) 0) ∪ halfRegion (Set.Ioc 0 (1/2)) ∧
    IsPathConnected (halfRegion (Set.Ico (-(1/2)) 0)) ∧
    IsPathConnected (halfRegion (Set.Ioc 0 (1/2))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem axis_valid : ValidModel axisModel := by
  sorry

theorem axis_bounds (p : Vector (Fin 4)) (hp : Probability p)
    (j : Fin 3) (x : ℝ) (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) :
    Score p (axisLaw j x) - Score p centerLaw ≤ x * axisMean p j ∧
    x * axisMean p j - x^2 ≤ (1-x^2)*(Score p (axisLaw j x) - Score p centerLaw) := by
  sorry

theorem axis_zero {p : Vector (Fin 4)} {j : Fin 3} {x : ℝ}
    (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) (ho : Optimal axisModel p (axisLaw j x))
    (hz : axisMean p j = 0) : p = centerLaw := by
  sorry

def labelCell (label : Vector (Fin 4) → Fin 3) (j : Fin 3) :=
  {p : Vector (Fin 4) | Probability p ∧ label p = j}

def choosesFit (label : Vector (Fin 4) → Fin 3) : Prop :=
  ∀ p, Probability p → ∃ x ∈ Set.Icc (-(1/4 : ℝ)) (1/4),
    Optimal axisModel p (axisLaw (label p) x)

theorem axis_label {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (x : ℝ) (hx : x ∈ Set.Icc (-(1/4 : ℝ)) (1/4)) (hn : x ≠ 0) :
    axisLaw j x ∈ labelCell label j := by
  sorry

theorem connected_forces_center {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (hc : IsPreconnected (labelCell label j)) :
    label centerLaw = j := by
  sorry

theorem arbitrary_partition {label : Vector (Fin 4) → Fin 3} (hs : choosesFit label)
    (j : Fin 3) (hne : label centerLaw ≠ j) : ¬ IsPreconnected (labelCell label j) := by
  sorry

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
  sorry

omit [Fintype O] in
theorem emitted_continuous (observe : (E → G) → O) : Continuous (emitted observe) := by
  sorry

omit [Fintype E] in
theorem productDomain_path_connected [Nonempty G] :
    IsPathConnected (productDomain : Set (E → G → ℝ)) := by
  sorry

/-- Every topology represented by a finite generator has a connected ML region
    against an arbitrary larger model, without assuming parameter identifiability. -/
theorem finite_generator_region [Nonempty G] (observe : (E → G) → O)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : emitted observe '' productDomain ⊆ M) :
    IsPathConnected (Region M (emitted observe '' productDomain)) := by
  sorry

/-- A restricted family such as a clock or continuous-time model needs only a
    path-connected parameter domain and continuous normalized random-choice laws. -/
theorem restricted_generator_region {Θ : Type*} [TopologicalSpace Θ]
    (observe : (E → G) → O) {D : Set Θ} (hD : IsPathConnected D)
    (parameters : Θ → E → G → ℝ) (hpar : ContinuousOn parameters D)
    (_hnorm : ∀ θ ∈ D, parameters θ ∈ productDomain)
    {M : Set (O → ℝ)} (hM : ValidModel M)
    (hsub : ∀ θ ∈ D, emitted observe (parameters θ) ∈ M) :
    IsPathConnected (Region M ((emitted observe ∘ parameters) '' D)) := by
  sorry

end
end MLRegionsChallenge
