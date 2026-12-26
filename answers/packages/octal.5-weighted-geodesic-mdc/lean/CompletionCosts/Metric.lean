module
public import CompletionCosts.Model

@[expose] public noncomputable section

namespace CompletionCosts

open Finset

theorem faceResidual {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (F : Finset ι) (T P x : β)
    (base : ∀ i ∈ F, coords P i = 0) (vanish : ∀ i ∈ F, coords x i = 0)
    (keep : ∀ i ∉ F, coords P i = coords T i)
    (ambient : (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ F, (coords T i)^2) :
    (dist T P)^2 + (∑ i, (coords P i - coords x i)^2) ≤ (dist T x)^2 := by
  have part (u : ι → ℝ) : (∑ i, u i) = (∑ i ∈ F, u i) + ∑ i ∈ univ \ F, u i := by simp
  apply le_trans _ ambient
  apply le_of_eq
  rw [segment, part (fun i => (coords P i - coords x i)^2),
    part (fun i => (coords T i - coords x i)^2), ← add_assoc, ← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    simp [base i hi, vanish i hi]
  · refine sum_congr rfl fun i hi => ?_
    rw [keep i (mem_sdiff.mp hi).2]

theorem closestFace {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (injective : Function.Injective coords)
    (F : Finset ι) (T P : β) (admissible : Set β) (point : P ∈ admissible)
    (vanish : ∀ x ∈ admissible, ∀ i ∈ F, coords x i = 0)
    (keep : ∀ i ∉ F, coords P i = coords T i)
    (ambient : ∀ x : β, (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ F, (coords T i)^2) :
    ∀ x ∈ admissible, dist T P ≤ dist T x ∧ (dist T x = dist T P → x = P) := by
  intro x hx
  have lower := faceResidual coords F T P x (vanish P point) (vanish x hx)
    keep (ambient x) segment
  have nn : 0 ≤ ∑ i, (coords P i - coords x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_right nn).trans lower), ?_⟩
  intro eq
  rw [eq] at lower
  have zero : (∑ i, (coords P i - coords x i)^2) = 0 :=
    le_antisymm (by linarith only [lower]) nn
  apply injective
  funext i
  have val := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp zero i (mem_univ _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp val)).symm

private lemma approxInfimum {β : Type*} [MetricSpace β] {T P : β}
    {S : Set β} {k : ℝ} (nonneg : 0 ≤ k) (lower : ∀ x ∈ S, dist T P ≤ dist T x)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ x ∈ S, dist T x ≤ dist T P + ε * k) :
    IsGLB ((dist T ·) '' S) (dist T P) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact lower x hx
  · intro b hb
    by_contra! h
    have hk : 0 < k + 1 := by linarith
    let ε := (b - dist T P) / (k + 1)
    have pos : 0 < ε := div_pos (sub_pos.mpr h) hk
    obtain ⟨x, hx, near⟩ := approx ε pos
    have ord : b ≤ dist T x := hb ⟨x, hx, rfl⟩
    have eq : ε * (k + 1) = b - dist T P := div_mul_cancel₀ _ hk.ne'
    linarith

private lemma segmentDistance {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (D : Finset ι) (P x : β) (ε : ℝ) (pos : 0 < ε)
    (base : ∀ i ∈ D, coords P i = 0)
    (change : ∀ i, coords x i = if i ∈ D then ε else coords P i)
    (segment : (dist P x)^2 = ∑ i, (coords P i - coords x i)^2) :
    dist P x = ε * Real.sqrt (D.card : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [segment, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ = ∑ i ∈ D, (coords P i - coords x i)^2 := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp [change i, hi]
    _ = ∑ _i ∈ D, ε^2 := by
      apply sum_congr rfl
      intro i hi
      simp [base i hi, change i, hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem positiveFace {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (injective : Function.Injective coords)
    (R E : Finset ι) (same : E.card = R.card)
    (T P : β) (admissible : Set β) (point : P ∈ admissible)
    (nonneg : ∀ i, 0 ≤ coords T i) (support : ∀ i, i ∈ R ↔ 0 < coords T i)
    (vanish : ∀ x ∈ admissible, ∀ i ∈ R \ E, coords x i = 0)
    (keep : ∀ i ∉ R \ E, coords P i = coords T i)
    (ambient : ∀ x : β, (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ R \ E, (coords T i)^2)
    (extend : ∀ ε : ℝ, 0 < ε → ∃ x ∈ admissible,
      (∀ i, coords x i = if i ∈ E \ R then ε else coords P i) ∧
      (dist P x)^2 = ∑ i, (coords P i - coords x i)^2) :
    let strict := {x ∈ admissible | (univ.filter fun i => 0 < coords x i).card = R.card}
    IsGLB ((dist T ·) '' strict) (dist T P) ∧
    ((∃ x ∈ strict, dist T x = dist T P) ↔ R \ E = ∅) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ strict, (univ.filter fun i => 0 < coords x i) = E ∧
      dist P x = ε * Real.sqrt ((E \ R).card : ℝ) ∧
      dist T x ≤ dist T P + ε * Real.sqrt ((E \ R).card : ℝ) := by
  intro strict
  have closest := closestFace coords injective (R \ E) T P admissible point vanish keep ambient segment
  have present : (univ.filter fun i => 0 < coords P i) = R ∩ E := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_inter]
    by_cases h : i ∈ R \ E
    · simp [vanish P point i h, (mem_sdiff.mp h).2]
    rw [keep i h, ← support]
    exact ⟨fun hi => ⟨hi, by_contra fun ne => h (mem_sdiff.mpr ⟨hi, ne⟩)⟩, And.left⟩
  have zero (i : ι) (h : i ∈ E \ R) : coords P i = 0 := by
    have nr := (mem_sdiff.mp h).2
    rw [keep i (fun inc => nr (mem_sdiff.mp inc).1)]
    exact le_antisymm (le_of_not_gt fun hi => nr ((support i).mpr hi)) (nonneg i)
  have approximate (ε : ℝ) (pos : 0 < ε) : ∃ x ∈ strict,
      (univ.filter fun i => 0 < coords x i) = E ∧
      dist P x = ε * Real.sqrt ((E \ R).card : ℝ) ∧
      dist T x ≤ dist T P + ε * Real.sqrt ((E \ R).card : ℝ) := by
    obtain ⟨x, hx, change, seg⟩ := extend ε pos
    have exactSupport : (univ.filter fun i => 0 < coords x i) = E := by
      ext i
      have hp := Finset.ext_iff.mp present i
      simp only [mem_filter, mem_univ, true_and, mem_inter] at hp ⊢
      rw [change]
      split
      · rename_i inc
        exact iff_of_true pos (mem_sdiff.mp inc).1
      · rename_i out
        rw [hp]
        exact ⟨And.right, fun he => ⟨by_contra fun nr => out (mem_sdiff.mpr ⟨he,nr⟩), he⟩⟩
    have dx := segmentDistance coords _ P x ε pos zero change seg
    exact ⟨x, ⟨hx, by rw [exactSupport, same]⟩, exactSupport, dx,
      by rw [← dx]; exact dist_triangle T P x⟩
  refine ⟨approxInfimum (Real.sqrt_nonneg ((E \ R).card : ℝ))
    (fun x hx => (closest x hx.1).1) ?_, ?_, approximate⟩
  · intro ε pos
    obtain ⟨x, hx, _, _, near⟩ := approximate ε pos
    exact ⟨x, hx, near⟩
  constructor
  · rintro ⟨x, hx, he⟩
    have eq := (closest x hx.1).2 he
    subst x
    have size : (univ.filter fun i => 0 < coords P i).card = R.card := hx.2
    rw [present] at size
    have sub := eq_of_subset_of_card_le (inter_subset_left (s₁ := R) (s₂ := E)) size.ge
    exact sdiff_eq_empty_iff_subset.mpr (fun _ h => (mem_inter.mp (sub.ge h)).2)
  · intro empty
    have sub := sdiff_eq_empty_iff_subset.mp empty
    refine ⟨P, ⟨point, ?_⟩, rfl⟩
    rw [present, inter_eq_left.mpr sub]

end CompletionCosts
