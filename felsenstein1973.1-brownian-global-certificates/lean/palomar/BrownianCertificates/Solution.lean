import BrownianCertificates.Main

/-! Independent target signatures. Draft source review only; not compiled. -/
noncomputable section
open scoped BigOperators
open Matrix

namespace BrownianCertificatesChallenge
open BrownianCertificates
variable {n E : Type*} [Fintype n] [Fintype E] [DecidableEq n]

theorem logdet_le_trace_sub_card (K : Matrix n n ℝ) (hK : K.PosDef) :
    Real.log K.det ≤ K.trace - Fintype.card n := by
  exact BrownianCertificates.logdet_le_trace_sub_card K hK

theorem scaled_global_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w ≤ -2 * Real.log A.det - Fintype.card n +
      (Fintype.card n : ℝ) * Real.log rho := by
  exact BrownianCertificates.scaled_global_factor_bound v D w A rho hA hrho hw hK hcert

theorem global_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (A : Matrix n n ℝ) (hA : A.det ≠ 0)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, factorEnergy A (v e) ≤ D e) :
    score v D w ≤ -2 * Real.log A.det - Fintype.card n := by
  exact BrownianCertificates.global_factor_bound v D w A hA hw hK hcert

theorem candidate_gap (v : E → n → ℝ) (D w w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hK0 : (precision v w0).PosDef)
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w - score v D w0 ≤ linearCost D w0 - Fintype.card n +
      (Fintype.card n : ℝ) * Real.log rho := by
  exact BrownianCertificates.candidate_gap v D w w0 A rho hA hrho hw hK hK0 hfactor hcert

theorem optimal_scale (v : E → n → ℝ) (D w : E → ℝ)
    (hK : (precision v w).PosDef) (hc : 0 < linearCost D w)
    (hd : 0 < (Fintype.card n : ℝ)) (t : ℝ) (ht : 0 < t) :
    score v D (scaleWeights t w) ≤
      score v D (scaleWeights ((Fintype.card n : ℝ) / linearCost D w) w) := by
  exact BrownianCertificates.optimal_scale v D w hK hc hd t ht

theorem normalized_candidate_gap (v : E → n → ℝ) (D w w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ)
    (hA : A.det ≠ 0) (hrho : 0 < rho)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hK0 : (precision v w0).PosDef)
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hc : 0 < linearCost D w0) (hd : 0 < (Fintype.card n : ℝ))
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    score v D w -
        score v D (scaleWeights ((Fintype.card n : ℝ) / linearCost D w0) w0) ≤
      (Fintype.card n : ℝ) *
        Real.log (linearCost D w0 * rho / Fintype.card n) := by
  exact BrownianCertificates.normalized_candidate_gap v D w w0 A rho hA hrho hw hK hK0 hfactor hc hd hcert

theorem normalized_ratio_ge_one (v : E → n → ℝ) (D w0 : E → ℝ)
    (A : Matrix n n ℝ) (rho : ℝ) (hw0 : ∀ e, 0 ≤ w0 e)
    (hd : 0 < (Fintype.card n : ℝ))
    (hfactor : Aᵀ * precision v w0 * A = 1)
    (hcert : ∀ e, factorEnergy A (v e) ≤ rho * D e) :
    1 ≤ linearCost D w0 * rho / Fintype.card n := by
  exact BrownianCertificates.normalized_ratio_ge_one v D w0 A rho hw0 hd hfactor hcert

theorem basisPrecision_posDef (B : Matrix n n ℝ) (d : n → ℝ)
    (hB : B.det ≠ 0) (hd : ∀ i, 0 < d i) : (basisPrecision B d).PosDef := by
  exact BrownianCertificates.basisPrecision_posDef B d hB hd

theorem basisPrecision_attains (S B P : Matrix n n ℝ) (d : n → ℝ)
    (hB : B.det ≠ 0) (hP : P.det ≠ 0) (hBP : B * P = 1)
    (hd : ∀ i, 0 < d i)
    (hdata : ∀ i, (B * S * Bᵀ) i i = d i) :
    gaussianScore S (basisPrecision B d) = basisScore P d := by
  exact BrownianCertificates.basisPrecision_attains S B P d hB hP hBP hd hdata

theorem weighted_factor_bound (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (y : n → ℝ) (hP : P.det ≠ 0)
    (hy : ∀ i, 0 < y i) (hw : ∀ e, 0 ≤ w e)
    (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P y (v e) ≤ D e) :
    score v D w ≤ -2 * Real.log P.det - (∑ i, Real.log (y i)) - Fintype.card n := by
  exact BrownianCertificates.weighted_factor_bound v D w P y hP hy hw hK hcert

theorem exact_basis_bound (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (d : n → ℝ) (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hw : ∀ e, 0 ≤ w e)
    (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P d (v e) ≤ D e) :
    score v D w ≤ basisScore P d := by
  exact BrownianCertificates.exact_basis_bound v D w P d hP hd hw hK hcert

theorem anisotropic_gap (v : E → n → ℝ) (D w : E → ℝ)
    (P : Matrix n n ℝ) (d y : n → ℝ) (hP : P.det ≠ 0)
    (hd : ∀ i, 0 < d i) (hy : ∀ i, 0 < y i)
    (hw : ∀ e, 0 ≤ w e) (hK : (precision v w).PosDef)
    (hcert : ∀ e, pathEnergy P y (v e) ≤ D e) :
    score v D w - basisScore P d ≤ ∑ i, Real.log (d i / y i) := by
  exact BrownianCertificates.anisotropic_gap v D w P d y hP hd hy hw hK hcert

theorem path_certificate {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (P : Matrix I I ℝ) (v : E → I → ℝ) (path : E → Finset I)
    (y : I → ℝ) (D : E → ℝ)
    (hpath : ∀ e i, ((Pᵀ *ᵥ v e) i) ^ 2 = if i ∈ path e then 1 else 0)
    (hpack : ∀ e, (∑ i ∈ path e, y i) ≤ D e) :
    ∀ e, pathEnergy P y (v e) ≤ D e := by
  exact BrownianCertificates.path_certificate P v path y D hpath hpack

theorem path_sum_le_card_mul {I : Type*} [Fintype I]
    (path : Finset I) (d : I → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hcycle : ∀ e ∈ path, d e ≤ D) :
    (∑ e ∈ path, d e) ≤ (Fintype.card I : ℝ) * D := by
  exact BrownianCertificates.path_sum_le_card_mul path d D hD hcycle

theorem edgeScore_max (d t : ℝ) (hd : 0 < d) (ht : 0 < t) :
    edgeScore d t ≤ edgeScore d d := by
  exact BrownianCertificates.edgeScore_max d t hd ht

theorem sum_edgeScore_max {I : Type*} [Fintype I]
    (d t : I → ℝ) (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i) :
    (∑ i, edgeScore (d i) (t i)) ≤ ∑ i, edgeScore (d i) (d i) := by
  exact BrownianCertificates.sum_edgeScore_max d t hd ht

theorem basisScore_eq_edgeScore {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    basisScore P d = -2 * Real.log P.det + ∑ i, edgeScore (d i) (d i) := by
  exact BrownianCertificates.basisScore_eq_edgeScore P d hd

theorem gaussianScore_eq_atomic (S : Matrix n n ℝ)
    (v : E → n → ℝ) (w : E → ℝ) :
    gaussianScore S (precision v w) = score v (fun e => empiricalCost S (v e)) w := by
  exact BrownianCertificates.gaussianScore_eq_atomic S v w

theorem meanSquareDistance_nonneg {U J : Type*} [Fintype J]
    (x : U → J → ℝ) (a b : U) : 0 ≤ meanSquareDistance x a b := by
  exact BrownianCertificates.meanSquareDistance_nonneg x a b

theorem meanSquareDistance_shift {U J : Type*} [Fintype J]
    (x : U → J → ℝ) (shift : J → ℝ) (a b : U) :
    meanSquareDistance (fun u j => x u j - shift j) a b = meanSquareDistance x a b := by
  exact BrownianCertificates.meanSquareDistance_shift x shift a b

end BrownianCertificatesChallenge
