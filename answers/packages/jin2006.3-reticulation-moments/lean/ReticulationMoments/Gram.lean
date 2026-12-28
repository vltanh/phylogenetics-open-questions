module

public import ReticulationMoments.Spectral

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable {q : ℕ}

abbrev Coeff (q : ℕ) := Fin q → ℝ

def polyVal (c : Coeff q) (t : Probability) : ℝ := ∑ i, c i * (t:ℝ)^i.val

lemma poly_add (c d : Coeff q) (t : Probability) :
    polyVal (c+d) t = polyVal c t + polyVal d t := by
  simp [polyVal,add_mul,sum_add_distrib]

lemma poly_smul (r : ℝ) (c : Coeff q) (t : Probability) :
    polyVal (r • c) t = r * polyVal c t := by
  simp [polyVal,mul_assoc,mul_sum]

lemma poly_cont (c : Coeff q) : Continuous (polyVal c) := by
  unfold polyVal
  fun_prop

lemma poly_nonzero (c : Coeff q) (ne : c ≠ 0) : ∃ t, polyVal c t ≠ 0 := by
  by_contra! z
  apply ne
  apply separates (R := Unit) (fun i _ => i.val) (fun _ _ h => Fin.ext (congrFun h ()))
  intro g
  simpa [series, monoTerm, polyVal] using z (g ())

def powerVector (i : Fin q) : Coeff q := Pi.single i 1

lemma poly_basis (i : Fin q) (t : Probability) : polyVal (powerVector i) t = (t:ℝ)^i.val := by
  simp [polyVal,powerVector,Pi.single_apply]

lemma decompose (c : Coeff q) : ∑ i, c i • powerVector i = c := by
  ext j
  simp [powerVector, Pi.single_apply]

variable (ν : ProbabilityMeasure Probability)

def integrand (k : ℕ) (c d : Coeff q) (t : Probability) :=
  (t:ℝ)^k * (polyVal c t * polyVal d t)

lemma integrand_int (k : ℕ) (c d : Coeff q) :
    Integrable (integrand k c d) (ν : Measure Probability) :=
  compact_int ν ((continuous_subtypeVal.pow k).mul ((poly_cont c).mul (poly_cont d)))

def pairMoment (k : ℕ) (c d : Coeff q) : ℝ :=
  ∫ t, integrand k c d t ∂(ν : Measure Probability)

lemma pair_comm (k : ℕ) (c d : Coeff q) : pairMoment ν k c d = pairMoment ν k d c := by
  unfold pairMoment
  simp only [integrand,mul_comm (polyVal c _)]

lemma pair_add (k : ℕ) (c d e : Coeff q) :
    pairMoment ν k (c+d) e = pairMoment ν k c e + pairMoment ν k d e := by
  unfold pairMoment
  rw [← integral_add (integrand_int ν k c e) (integrand_int ν k d e)]
  simp only [integrand,poly_add,add_mul,mul_add]

lemma pair_smul (k : ℕ) (r : ℝ) (c d : Coeff q) :
    pairMoment ν k (r • c) d = r • pairMoment ν k c d := by
  unfold pairMoment
  rw [smul_eq_mul,← integral_const_mul]
  congr 1
  ext t
  unfold integrand
  rw [poly_smul]
  ring

def gram (k : ℕ) : Coeff q →ₗ[ℝ] Coeff q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pairMoment ν k) (pair_add ν k) (pair_smul ν k)
    (fun x y z => by rw [pair_comm, pair_add, pair_comm _ _ y, pair_comm _ _ z])
    (fun r x y => by rw [pair_comm, pair_smul, pair_comm _ _ y])

lemma gram_comm (k : ℕ) (c d : Coeff q) : gram ν k c d = gram ν k d c :=
  pair_comm ν k c d

lemma gram_pd (full : FullSupport ν) (c : Coeff q) (ne : c ≠ 0) : 0 < gram ν 0 c c := by
  change 0 < pairMoment ν 0 c c
  simpa [pairMoment,integrand] using positive_square ν full (poly_cont c) (poly_nonzero c ne)

lemma gram_bounds (c : Coeff q) : 0 ≤ gram ν 1 c c ∧ gram ν 1 c c ≤ gram ν 0 c c := by
  constructor
  · apply integral_nonneg
    intro t
    exact mul_nonneg (pow_nonneg t.property.1 _) (mul_self_nonneg _)
  apply integral_mono (integrand_int ν 1 c c) (integrand_int ν 0 c c)
  intro t
  simp only [integrand,pow_one,pow_zero]
  exact mul_le_mul_of_nonneg_right t.property.2 (mul_self_nonneg _)

lemma gram_step (c : Coeff (q+1)) (i : Fin q) :
    gram ν 0 c (powerVector i.succ) = gram ν 1 c (powerVector i.castSucc) := by
  change pairMoment ν 0 c _ = pairMoment ν 1 c _
  unfold pairMoment
  congr 1
  ext t
  simp only [integrand,poly_basis,Fin.val_succ,Fin.val_castSucc,pow_succ,pow_zero]
  ring

lemma gram_moment (k : ℕ) (i : Fin q) :
    gram ν k (powerVector i) (powerVector i) = marginalMoment ν (k + (i.val + i.val)) := by
  change pairMoment ν k _ _ = _
  simp only [pairMoment,marginalMoment,integrand,poly_basis,pow_add]

end

end ReticulationMoments.Proof
