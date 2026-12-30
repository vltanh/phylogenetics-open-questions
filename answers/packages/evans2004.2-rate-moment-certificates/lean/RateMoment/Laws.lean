module

public import RateMoment.Embed

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory

variable {μ ν : Measure ℝ} {d : ℕ}

theorem integrable_transform (hμ : admissible d μ) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun r => Real.exp (-u*r)) μ := by
  let := hμ.1
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
  · exact (show Continuous (fun r => Real.exp (-u*r)) by fun_prop).aestronglyMeasurable
  · filter_upwards [hμ.2.1] with r hr
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le

theorem law_tripod_formula (hμ : admissible d μ) {u : ℝ} (hu : 2 < u) (x y z : Bool) :
    lawTripod μ u x y z =
    (1 + (letter x + letter y + letter z) * lawLaplace μ u +
      letter x * letter y * lawLaplace μ 4 +
      (letter x + letter y) * letter z * lawLaplace μ (2*u) +
      letter x * letter y * letter z * lawLaplace μ (u+4)) / 8 := by
  let := hμ.1
  have h1 := integrable_const (μ := μ) (1 : ℝ)
  have ha := (integrable_transform hμ (by linarith : 0 ≤ u)).const_mul
    (letter x + letter y + letter z)
  have hb := (integrable_transform hμ (by norm_num : (0:ℝ) ≤ 4)).const_mul
    (letter x * letter y)
  have hc := (integrable_transform hμ (by linarith : 0 ≤ 2*u)).const_mul
    ((letter x + letter y) * letter z)
  have hd := (integrable_transform hμ (by linarith : 0 ≤ u+4)).const_mul
    (letter x * letter y * letter z)
  simp only [lawTripod,single_pattern,integral_div]
  erw [integral_add (((h1.add ha).add hb).add hc) hd]
  erw [integral_add ((h1.add ha).add hb) hc]
  erw [integral_add (h1.add ha) hb]
  erw [integral_add h1 ha]
  simp [integral_const_mul,lawLaplace]

theorem law_tripod_readouts (hμ : admissible d μ) {u : ℝ} (hu : 2 < u) :
    (∑ x, ∑ y, ∑ z, lawTripod μ u x y z * (letter x * letter y)) = lawLaplace μ 4 ∧
    (∑ x, ∑ y, ∑ z, lawTripod μ u x y z * letter z) = lawLaplace μ u ∧
    (∑ x, ∑ y, ∑ z, lawTripod μ u x y z * (letter x * letter z)) = lawLaplace μ (2*u) ∧
    (∑ x, ∑ y, ∑ z, lawTripod μ u x y z * (letter x * letter y * letter z)) =
      lawLaplace μ (u+4) := by
  simp only [Fintype.sum_bool, law_tripod_formula hμ hu,
    show letter false = 1 from rfl, show letter true = -1 from rfl]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- `prop:readout` The readout equivalence holds for probability measures. -/
theorem law_tripod_iff (hμ : admissible d μ) (hν : admissible d ν)
    {u t : ℝ} (hu : 2 < u) (ht : 2 < t) :
    lawTripod μ u = lawTripod ν t ↔ ∀ j, lawLaplace μ (nodes u j) = lawLaplace ν (nodes t j) := by
  constructor
  · intro h
    have hw' := law_tripod_readouts hμ hu
    rw [h] at hw'
    have hv' := law_tripod_readouts hν ht
    intro i
    fin_cases i
    · exact hw'.1.symm.trans hv'.1
    · exact hw'.2.1.symm.trans hv'.2.1
    · exact hw'.2.2.1.symm.trans hv'.2.2.1
    · exact hw'.2.2.2.symm.trans hv'.2.2.2
  · intro h
    have ha : lawLaplace μ 4 = lawLaplace ν 4 := h 0
    have hb : lawLaplace μ u = lawLaplace ν t := h 1
    have hc : lawLaplace μ (2*u) = lawLaplace ν (2*t) := h 2
    have hd : lawLaplace μ (u+4) = lawLaplace ν (t+4) := h 3
    funext x y z
    rw [law_tripod_formula hμ hu, law_tripod_formula hν ht, ha,hb,hc,hd]

theorem scalar_representation {h : ℝ → ℝ} (hr : represented d h) :
    ∃ (a : Fin (d+1) → ℝ) (b : ℝ), ∀ x : ℝ, 0 < x →
    h x = (∑ j, a j * x^j.val) + b * Real.exp (-4*x) := by
  obtain ⟨L,hL⟩ := hr
  let e (j : Fin (d+1)) : (Fin (d+1) → ℝ) × ℝ := (Pi.single j 1,0)
  let c : (Fin (d+1) → ℝ) × ℝ := (0,1)
  refine ⟨fun j => L (e j), L c, ?_⟩
  intro x hx
  have hv : probes d x = (∑ j : Fin (d+1), x^j.val • e j) + Real.exp (-4*x) • c := by
    apply Prod.ext
    · funext i
      simp only [probes,e,c,Prod.fst_add,Prod.smul_fst,Prod.fst_sum,
        Finset.sum_apply,smul_zero,add_zero]
      simp [Pi.smul_apply,Pi.single_apply]
    · simp [probes,e,c,Prod.snd_sum]
  rw [hL _ hx,hv,map_add,map_sum,map_smul,smul_eq_mul,mul_comm (Real.exp _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem average_scalar (hμ : admissible d μ) {h : ℝ → ℝ}
    (a : Fin (d+1) → ℝ) (b : ℝ)
    (hh : ∀ x : ℝ, 0 < x → h x = (∑ j, a j * x^j.val) + b * Real.exp (-4*x)) :
    (∫ x, h x ∂μ) = (∑ j, a j * lawMoment μ j.val) + b * lawLaplace μ 4 := by
  have hi (j : Fin (d+1)) (_ : j ∈ Finset.univ) :
      Integrable (fun x => a j * x^j.val) μ :=
    (hμ.2.2 _ (Nat.le_of_lt_succ j.isLt)).const_mul _
  have he : h =ᵐ[μ] (fun x => (∑ j, a j * x^j.val) + b * Real.exp (-4*x)) :=
    hμ.2.1.mono hh
  rw [integral_congr_ae he,integral_add (integrable_finsetSum _ hi)
    ((integrable_transform hμ (by norm_num : (0:ℝ) ≤ 4)).const_mul b),
    integral_finsetSum _ hi]
  simp only [integral_const_mul,lawMoment,lawLaplace]

/-- `thm:feature` Identified expectations on arbitrary positive probability laws. -/
theorem identified_laws_iff (d : ℕ) (h : ℝ → ℝ) : identifiedLaws d h ↔ represented d h := by
  refine ⟨fun hh => (identified_iff _ _).mp (identified_of_laws hh),?_⟩
  intro hr μ ν u t hμ hν hu ht hm hf _ _
  obtain ⟨a,b,hh⟩ := scalar_representation hr
  have hl : lawLaplace μ 4 = lawLaplace ν 4 := (law_tripod_iff hμ hν hu ht).mp hf 0
  rw [average_scalar hμ a b hh,average_scalar hν a b hh,hl]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [hm j.val (Nat.le_of_lt_succ j.isLt)])

theorem law_laplace_strict (hμ : admissible d μ) :
    StrictAntiOn (lawLaplace μ) (Set.Ici 0) := by
  intro u hu t ht hut
  let := hμ.1
  have h1 := integrable_transform hμ hu
  have h2 := integrable_transform hμ ht
  let f (r : ℝ) := Real.exp (-u*r) - Real.exp (-t*r)
  have hp : ∀ᵐ r ∂μ, 0 < f r := by
    filter_upwards [hμ.2.1] with r hr
    exact sub_pos.mpr (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (neg_lt_neg hut) hr))
  have hz : 0 ≤ᵐ[μ] f := hp.mono (fun _ h => h.le)
  have hn : ¬ f =ᵐ[μ] 0 := by
    intro h
    obtain ⟨r,hr,he⟩ := (hp.and h).exists
    exact hr.ne' he
  have hi := (integral_nonneg_of_ae hz).lt_of_ne (Ne.symm
    (mt (integral_eq_zero_iff_of_nonneg_ae hz (h1.sub h2)).mp hn))
  unfold f at hi
  rw [integral_sub h1 h2] at hi
  exact sub_pos.mp hi

/-- `prop:order` The same comparison holds for arbitrary positive rate laws. -/
theorem law_clock_comparison (hμ : admissible d μ) (hν : admissible d ν)
    {u t : ℝ} (hu : 2 < u) (ht : 2 < t) (h : lawTripod μ u = lawTripod ν t) :
    (u < 4 ↔ t < 4) ∧ (u = 4 ↔ t = 4) ∧ (4 < u ↔ 4 < t) := by
  have hh := (law_tripod_iff hμ hν hu ht).mp h
  have ha : lawLaplace μ 4 = lawLaplace ν 4 := hh 0
  have hb : lawLaplace μ u = lawLaplace ν t := hh 1
  have h4 : (4:ℝ) ∈ Set.Ici 0 := by norm_num
  have hu' : u ∈ Set.Ici 0 := by exact show 0 ≤ u by linarith
  have ht' : t ∈ Set.Ici 0 := by exact show 0 ≤ t by linarith
  have fw := law_laplace_strict hμ
  have fv := law_laplace_strict hν
  have hlt : u < 4 ↔ t < 4 := by rw [← fw.lt_iff_gt h4 hu',ha,hb,fv.lt_iff_gt h4 ht']
  have hgt : 4 < u ↔ 4 < t := by rw [← fw.lt_iff_gt hu' h4,ha,hb,fv.lt_iff_gt ht' h4]
  exact ⟨hlt,by rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,hlt,hgt],hgt⟩

/-- `thm:clock` Universal edge recovery for arbitrary positive laws. -/
theorem law_clock_iff (d : ℕ) {u : ℝ} (hu : 2 < u) :
    (∀ (μ ν : Measure ℝ) (t : ℝ), admissible d μ → admissible d ν →
      2 < t → (∀ k ≤ d, lawMoment μ k = lawMoment ν k) →
      lawTripod μ u = lawTripod ν t → u = t) ↔ u = 4 := by
  constructor
  · intro h
    have he : clockIdentified d 2 u := by
      intro ι κ _ _ μ ν t hp hq _ _ ht hm hh
      have hs := positive_supported μ hp
      have hv := positive_supported ν hq
      apply h _ _ t (atomic_admissible _ _ _ hs) (atomic_admissible _ _ _ hv) ht
      · intro k hk
        rw [lawMoment, lawMoment, atomic_average _ _ hs, atomic_average _ _ hv]
        exact hm k hk
      · rwa [atomic_tripod _ _ hs, atomic_tripod _ _ hv]
    exact ((clock_identified_iff d (by norm_num : (1:ℝ) ≤ 2) hu).mp he).resolve_left (by norm_num)
  · intro he μ ν t hμ hν ht _ hh
    exact he.trans ((law_clock_comparison hμ hν hu ht hh).2.1.mp he).symm

end RateMoment
