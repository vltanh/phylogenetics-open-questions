import CertifiedSampling.Curve

namespace CertifiedSampling

theorem combine_three (V : Fin 3 → Point) (coeff : Fin 3 → ℝ) (c : Fin 3) :
    combine Finset.univ Finset.univ_nonempty V coeff c =
      max (coeff 0+V 0 c) (max (coeff 1+V 1 c) (coeff 2+V 2 c)) := by
  apply le_antisymm
  · apply combine_le
    intro i hi
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (le_combine Finset.univ_nonempty V coeff c (Finset.mem_univ 0))
      (max_le (le_combine Finset.univ_nonempty V coeff c (Finset.mem_univ 1))
        (le_combine Finset.univ_nonempty V coeff c (Finset.mem_univ 2)))

/-- Three synthetic vertices contain the entire real interval, not just a finite sample. -/
theorem enclosing_representation {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    curve t = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (enclosingCoefficients b t) := by
  funext c
  rw [combine_three]
  fin_cases c
  · change 2*t = max (0+2*a) (max (2*(t-b)+2*b) (t-b+2*a))
    have h₁ : 0+2*a ≤ 2*(t-b)+2*b := by linarith
    have h₂ : t-b+2*a ≤ 2*(t-b)+2*b := by linarith
    rw [max_eq_left h₂, max_eq_right h₁]
    ring
  · change t = max (0+(2*a-b)) (max (2*(t-b)+b) (t-b+b))
    have h₁ : 2*(t-b)+b ≤ t-b+b := by linarith
    have h₂ : 0+(2*a-b) ≤ t-b+b := by linarith
    rw [max_eq_right h₁, max_eq_right h₂]
    ring
  · change (0:ℝ) = max (0+0) (max (2*(t-b)+0) (t-b+0))
    have h₁ : 2*(t-b)+0 ≤ t-b+0 := by linarith
    have h₂ : t-b+0 ≤ 0+0 := by linarith
    rw [max_eq_right h₁, max_eq_left h₂]
    ring

theorem curve_strict {t : ℝ} (ht : t < 0) : IsStrictlyOrdered (curve t) := by
  constructor <;> dsimp [curve] <;> linarith

theorem enclosing_strict {a b : ℝ} (hab : a ≤ b) (hb : b < 0) (i : Fin 3) :
    IsStrictlyOrdered (enclosingVertices a b i) := by
  fin_cases i
  · change 2*a < 2*a-b ∧ 2*a-b < 0
    constructor <;> linarith
  · change 2*b < b ∧ b < 0
    constructor <;> linarith
  · change 2*a < b ∧ b < 0
    constructor <;> linarith

theorem ordered_enclosing_representation (x : Point) {a b : ℝ}
    (hlower : 2*a ≤ x 0) (hgap : x 0-x 1 ≤ b) (hupper : x 1 ≤ b)
    (hroot : x 2 = 0) :
    x = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (orderedCoefficients b x) := by
  funext c
  rw [combine_three]
  fin_cases c
  · change x 0 = max (0+2*a) (max (x 0-2*b+2*b) (x 1-b+2*a))
    have h₁ : 0+2*a ≤ x 0-2*b+2*b := by linarith
    have h₂ : x 1-b+2*a ≤ x 0-2*b+2*b := by linarith
    rw [max_eq_left h₂, max_eq_right h₁]
    ring
  · change x 1 = max (0+(2*a-b)) (max (x 0-2*b+b) (x 1-b+b))
    have h₁ : x 0-2*b+b ≤ x 1-b+b := by linarith
    have h₂ : 0+(2*a-b) ≤ x 1-b+b := by linarith
    rw [max_eq_right h₁, max_eq_right h₂]
    ring
  · change x 2 = max (0+0) (max (x 0-2*b+0) (x 1-b+0))
    have h₁ : x 0-2*b+0 ≤ 0 := by linarith
    have h₂ : x 1-b+0 ≤ 0 := by linarith
    rw [hroot]
    simpa only [zero_add] using (max_eq_left (max_le h₁ h₂)).symm

/-- Linear scans produce a zero-error triangle for the entire strict caterpillar cone. -/
theorem fixed_topology_triangle {I : Type*} [Fintype I] [Nonempty I] (U : I → Point)
    (hstrict : ∀ i, IsStrictlyOrdered (U i)) (hroot : ∀ i, U i 2 = 0) :
    (∀ i, U i = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices (sampleLower U) (sampleUpper U))
      (orderedCoefficients (sampleUpper U) (U i))) ∧
    (∀ j, IsStrictlyOrdered (enclosingVertices (sampleLower U) (sampleUpper U) j)) := by
  have ha : ∀ i, 2*sampleLower U ≤ U i 0 := by
    intro i
    have h : sampleLower U ≤ U i 0/2 := Finset.inf'_le _ (Finset.mem_univ i)
    linarith
  have hb₁ : ∀ i, U i 1 ≤ sampleUpper U := by
    intro i
    exact (le_max_left _ _).trans (Finset.le_sup' (fun j => max (U j 1) (U j 0 - U j 1)) (Finset.mem_univ i))
  have hb₂ : ∀ i, U i 0-U i 1 ≤ sampleUpper U := by
    intro i
    exact (le_max_right _ _).trans (Finset.le_sup' (fun j => max (U j 1) (U j 0 - U j 1)) (Finset.mem_univ i))
  have hbneg : sampleUpper U < 0 := by
    apply (Finset.sup'_lt_iff Finset.univ_nonempty).2
    intro i hi
    have hs := hstrict i
    have hr := hroot i
    apply max_lt_iff.mpr
    constructor <;> dsimp [IsStrictlyOrdered] at hs <;> linarith [hs.1, hs.2]
  have hab : sampleLower U ≤ sampleUpper U := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h₁ := ha i
    have h₂ := hb₁ i
    have h₃ := hb₂ i
    linarith
  exact ⟨fun i => ordered_enclosing_representation (U i) (ha i) (hb₂ i) (hb₁ i) (hroot i),
    fun j => enclosing_strict hab hbneg j⟩

theorem caterpillar_ultrametric (x : Point) (h : IsOrdered x) :
    IsUltrametric (caterpillar x) := by
  rcases h with ⟨h₀₁, h₁₂⟩
  have h₀₂ := h₀₁.trans h₁₂
  constructor
  · intro a b
    simp [caterpillar, eq_comm, max_comm]
  · intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [caterpillar, max_eq_right h₀₁, max_eq_right h₁₂, max_eq_right h₀₂,
        max_eq_left h₀₁, max_eq_left h₁₂, max_eq_left h₀₂]

theorem repeat_distance (x y : Point) :
    dist6 (repeatCoordinates x) (repeatCoordinates y) = dist x y := by
  simp [dist6, max6, min6, repeatCoordinates, dist, max3, min3,
    max_assoc, min_assoc]

theorem repeat_combination {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (V : A → Point) (coeff : A → ℝ) (c : Fin 6) :
    repeatCoordinates (combine S hS V coeff) c =
      S.sup' hS (fun s => coeff s+repeatCoordinates (V s) c) := by
  fin_cases c <;> rfl

/-- Positive weights exclude every omitted cyclic observation at zero loss. -/
theorem loss_zero_iff (D S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ)
    (hw : ∀ t ∈ D, 0 < w t) : loss D S hS w = 0 ↔ D ⊆ S := by
  constructor
  · intro hz t ht
    have hterm : w t*residual S hS t ≤ loss D S hS w := by
      exact Finset.single_le_sum (f := fun s => w s * residual S hS s)
        (fun s hs => mul_nonneg (le_of_lt (hw s hs)) (residual_nonneg hS s)) ht
    have hpos := hw t ht
    have hnonneg := residual_nonneg hS t
    have hr : residual S hS t = 0 := by nlinarith
    exact (residual_zero_iff hS t).1 hr
  · intro hsub
    apply Finset.sum_eq_zero
    intro t ht
    rw [(residual_zero_iff hS t).2 (hsub ht), mul_zero]

/-- A quantitative bound that applies to every adaptive or randomized choice of rows. -/
theorem omission_bound (D S : Finset ℝ) (hS : S.Nonempty) (δ : ℝ)
    (hsep : ∀ t ∈ D, ∀ s ∈ S, t ≠ s → δ ≤ |t-s|) :
    δ * ((D \ S).card : ℝ) ≤ loss D S hS (fun _ => 1) := by
  classical
  have hpoint : ∀ t ∈ D \ S, δ ≤ residual S hS t := by
    intro t ht
    have htD := (Finset.mem_sdiff.mp ht).1
    have htS := (Finset.mem_sdiff.mp ht).2
    apply (le_trans ?_ (residual_ge_nearest hS t))
    apply Finset.le_inf'
    intro s hs
    exact hsep t htD s hs (fun heq => htS (heq.symm ▸ hs))
  calc
    δ * ((D \ S).card : ℝ) = ∑ t ∈ D \ S, δ := by simp [mul_comm]
    _ ≤ ∑ t ∈ D \ S, residual S hS t := Finset.sum_le_sum hpoint
    _ ≤ ∑ t ∈ D, residual S hS t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro t ht hnot
      exact residual_nonneg hS t
    _ = loss D S hS (fun _ => 1) := by simp [loss]

theorem unrestricted_zero_fit (D : Finset ℝ) (hD : D.Nonempty) (w : ℝ → ℝ) :
    ∑ t ∈ D, w t * dist (curve t)
      (projection Finset.univ Finset.univ_nonempty
        (enclosingVertices (lo D hD) (hi D hD)) (curve t)) = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  have hrep := enclosing_representation (lo_le hD ht) (le_hi hD ht)
  have hd := projection_nearest Finset.univ_nonempty
    (enclosingVertices (lo D hD) (hi D hD)) (curve t)
    (enclosingCoefficients (hi D hD) t)
  rw [← hrep, dist_self] at hd
  have hz := le_antisymm hd (dist_nonneg _ _)
  rw [hz, mul_zero]

end CertifiedSampling
