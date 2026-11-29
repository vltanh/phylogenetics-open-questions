import PairwiseInformation.Main
import PairwiseInformation.Concrete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Convert

/-! Exact finite-experiment information loss.  The weights can be the actual
multinomial masses. No large-sample approximation is used. -/
noncomputable section
namespace PairwiseInformation
open scoped BigOperators

/-- Directional multinomial log-likelihood score. -/
def score (p dp : Weights) (x : Counts) : ℝ :=
  x.a * (dp.a / p.a) + x.b * (dp.b / p.b) + x.c * (dp.c / p.c) +
    x.d * (dp.d / p.d) + x.e * (dp.e / p.e)

/-- The score used below is the actual derivative of log likelihood. -/
theorem logLikelihood_hasDerivAt (p : ℝ → Weights) (dp : Weights) (t : ℝ)
    (hp : Positive (p t)) (x : Counts)
    (ha : HasDerivAt (fun u => (p u).a) dp.a t)
    (hb : HasDerivAt (fun u => (p u).b) dp.b t)
    (hc : HasDerivAt (fun u => (p u).c) dp.c t)
    (hd : HasDerivAt (fun u => (p u).d) dp.d t)
    (he : HasDerivAt (fun u => (p u).e) dp.e t) :
    HasDerivAt (fun u => logLikelihood (p u) x) (score (p t) dp x) t := by
  rcases hp with ⟨hpa, hpb, hpc, hpd, hpe⟩
  convert (((((ha.log hpa.ne').const_mul (x.a : ℝ)).add
    ((hb.log hpb.ne').const_mul (x.b : ℝ))).add
    ((hc.log hpc.ne').const_mul (x.c : ℝ))).add
    ((hd.log hpd.ne').const_mul (x.d : ℝ))).add
    ((he.log hpe.ne').const_mul (x.e : ℝ)) using 1 <;> rfl

theorem score_fibre (p dp : Weights) (x y : Counts) (h : summary x = summary y) :
    score p dp y - score p dp x =
      ((y.a : ℝ) - x.a) * scoreContrast p dp := by
  obtain ⟨hb, hc, hd, he⟩ := (same_summary_iff x y).mp h
  have hb' : (x.a : ℝ) + x.b = y.a + y.b := by exact_mod_cast hb
  have hc' : (x.a : ℝ) + x.c = y.a + y.c := by exact_mod_cast hc
  have hd' : (x.a : ℝ) + x.d = y.a + y.d := by exact_mod_cast hd
  have he' : (x.e : ℝ) + 2 * y.a = y.e + 2 * x.a := by exact_mod_cast he
  unfold score scoreContrast
  rw [show (y.b : ℝ) = x.a + x.b - y.a by linarith,
      show (y.c : ℝ) = x.a + x.c - y.a by linarith,
      show (y.d : ℝ) = x.a + x.d - y.a by linarith,
      show (y.e : ℝ) = x.e + 2 * y.a - 2 * x.a by linarith]
  ring

/-- An unnormalized covariance contribution. For a fibre of probability W,
this is W times its conditional covariance. -/
def rawInformation {α : Type*} (F : Finset α) (w u v : α → ℝ) : ℝ :=
  (∑ x ∈ F, w x * u x * v x) -
    (∑ x ∈ F, w x * u x) * (∑ x ∈ F, w x * v x) / (∑ x ∈ F, w x)

def rawVariance {α : Type*} (F : Finset α) (w f : α → ℝ) : ℝ :=
  (∑ x ∈ F, w x * f x ^ 2) - (∑ x ∈ F, w x * f x) ^ 2 / (∑ x ∈ F, w x)

theorem weighted_affine_sum {α : Type*} (F : Finset α) (w f : α → ℝ) (a b : ℝ) :
    (∑ x ∈ F, w x * (a + f x * b)) =
      (∑ x ∈ F, w x) * a + (∑ x ∈ F, w x * f x) * b := by
  calc
    _ = ∑ x ∈ F, (w x * a + (w x * f x) * b) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

theorem weighted_affine_product {α : Type*} (F : Finset α) (w f : α → ℝ)
    (a b c d : ℝ) :
    (∑ x ∈ F, w x * (a + f x * b) * (c + f x * d)) =
      (∑ x ∈ F, w x) * (a * c) +
      (∑ x ∈ F, w x * f x) * (a * d + b * c) +
      (∑ x ∈ F, w x * f x ^ 2) * (b * d) := by
  calc
    _ = ∑ x ∈ F, (w x * (a * c) + (w x * f x) * (a * d + b * c) +
        (w x * f x ^ 2) * (b * d)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

theorem rawInformation_affine {α : Type*} (F : Finset α) (w f : α → ℝ)
    (hW : (∑ x ∈ F, w x) ≠ 0) (a b c d : ℝ) :
    rawInformation F w (fun x => a + f x * b) (fun x => c + f x * d) =
      rawVariance F w f * b * d := by
  unfold rawInformation
  rw [weighted_affine_product, weighted_affine_sum, weighted_affine_sum]
  unfold rawVariance
  field_simp [hW]
  <;> ring

theorem rawInformation_congr {α : Type*} (F : Finset α) (w u v u' v' : α → ℝ)
    (hu : ∀ x ∈ F, u x = u' x) (hv : ∀ x ∈ F, v x = v' x) :
    rawInformation F w u v = rawInformation F w u' v' := by
  have h1 : (∑ x ∈ F, w x * u x * v x) = (∑ x ∈ F, w x * u' x * v' x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hu x hx, hv x hx]
  have h2 : (∑ x ∈ F, w x * u x) = (∑ x ∈ F, w x * u' x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hu x hx]
  have h3 : (∑ x ∈ F, w x * v x) = (∑ x ∈ F, w x * v' x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hv x hx]
  simp only [rawInformation, h1, h2, h3]

theorem fibre_information_factor (F : Finset Counts) (w : Counts → ℝ)
    (hW : (∑ x ∈ F, w x) ≠ 0) (r : Counts)
    (hF : ∀ x ∈ F, summary x = summary r) (p dp dq : Weights) :
    rawInformation F w (score p dp) (score p dq) =
      rawVariance F w (fun x => (x.a : ℝ)) * scoreContrast p dp * scoreContrast p dq := by
  let a := score p dp r - (r.a : ℝ) * scoreContrast p dp
  let c := score p dq r - (r.a : ℝ) * scoreContrast p dq
  have hp : ∀ x ∈ F, score p dp x = a + (x.a : ℝ) * scoreContrast p dp := by
    intro x hx
    have h := score_fibre p dp r x (hF x hx).symm
    dsimp [a]
    nlinarith only [h]
  have hq : ∀ x ∈ F, score p dq x = c + (x.a : ℝ) * scoreContrast p dq := by
    intro x hx
    have h := score_fibre p dq r x (hF x hx).symm
    dsimp [c]
    nlinarith only [h]
  rw [rawInformation_congr F w _ _ _ _ hp hq]
  exact rawInformation_affine F w _ hW a _ c _

def fullInformation (Ω : Finset Counts) (w : Counts → ℝ) (p dp dq : Weights) : ℝ :=
  ∑ x ∈ Ω, w x * score p dp x * score p dq x

def compressedInformation (Ω : Finset Counts) (w : Counts → ℝ) (p dp dq : Weights) : ℝ :=
  ∑ s ∈ Ω.image summary,
    (∑ x ∈ Ω with summary x = s, w x * score p dp x) *
    (∑ x ∈ Ω with summary x = s, w x * score p dq x) /
      (∑ x ∈ Ω with summary x = s, w x)

def missingCountVariance (Ω : Finset Counts) (w : Counts → ℝ) : ℝ :=
  ∑ s ∈ Ω.image summary,
    rawVariance (Ω.filter (fun x => summary x = s)) w (fun x => (x.a : ℝ))

/-- Exact finite-sample information loss is an outer product with one scalar.
Take Ω to be all count vectors of sample size n and w to be their multinomial
masses. The formula remains true on any finite, positive weighted support. -/
theorem information_loss_rank_one (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (p dp dq : Weights) :
    fullInformation Ω w p dp dq - compressedInformation Ω w p dp dq =
      missingCountVariance Ω w * scoreContrast p dp * scoreContrast p dq := by
  unfold fullInformation compressedInformation missingCountVariance
  rw [← Finset.sum_fiberwise_of_maps_to (s := Ω) (t := Ω.image summary)
    (g := summary) (fun x hx => Finset.mem_image_of_mem summary hx)
    (fun x => w x * score p dp x * score p dq x)]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ s ∈ Ω.image summary,
        rawVariance (Ω.filter (fun x => summary x = s)) w (fun x => (x.a : ℝ)) *
          scoreContrast p dp * scoreContrast p dq := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨r, hr, hrs⟩ := Finset.mem_image.mp hs
      have hW : 0 < ∑ x ∈ Ω with summary x = s, w x := by
        apply Finset.sum_pos'
        · intro x hx
          exact (hw x (Finset.mem_filter.mp hx).1).le
        · exact ⟨r, Finset.mem_filter.mpr ⟨hr, hrs⟩, hw r hr⟩
      exact fibre_information_factor _ w hW.ne' r
        (fun x hx => (Finset.mem_filter.mp hx).2.trans hrs.symm) p dp dq
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- A genuine interior DNA model where pairwise compression preserves the
first-edge Fisher information at every sample size. -/
theorem dna_local_information_preserved (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (dq : Weights) :
    fullInformation Ω w (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
      (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) dq =
    compressedInformation Ω w (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
      (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) dq := by
  have h := information_loss_rank_one Ω w hw
    (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
    (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) dq
  rw [dna_interior_zero_score_contrast, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp h

end PairwiseInformation
