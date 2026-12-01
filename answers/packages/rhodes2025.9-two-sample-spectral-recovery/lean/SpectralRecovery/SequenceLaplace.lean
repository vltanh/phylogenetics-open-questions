import SpectralRecovery.SequenceRecurrence
import SpectralRecovery.Recovery

/-!
# Finite determination of the actual edge-profile Laplace samples

Each finite edge contributes two endpoint terms with the same positive linear
denominator; the root stem contributes one, with a zero second coefficient.
Clearing one denominator per edge gives literal `ExpTerm` values. Their
annihilators are derived in `SequenceRecurrence`, not assumed here.

The elementary integral of an exponential on its lifetime interval identifies
`edgeLaplaceIntegralFormula` with the Laplace transform of `profileDensity`.
That continuous integral interface, and Hausdorff uniqueness after the final
all-moments conclusion, are credited background in the manuscript.
-/

noncomputable section
namespace SpectralRecovery.Sequence

structure LaplacePiece where
  rate : ℝ
  leftCoeff : ℝ
  leftNode : ℝ
  rightCoeff : ℝ
  rightNode : ℝ

def LaplacePiece.sample (p : LaplacePiece) (k : ℕ) : ℝ :=
  (p.leftCoeff * p.leftNode^k - p.rightCoeff * p.rightNode^k) /
    ((k:ℝ) + p.rate)

def sampleSum : List LaplacePiece → Sequence
  | [] => 0
  | p :: ps => fun k => p.sample k + sampleSum ps k

def commonDenominator : List LaplacePiece → Sequence
  | [] => fun _ => 1
  | p :: ps => fun k => ((k:ℝ) + p.rate) * commonDenominator ps k

def endpointFactors : List LaplacePiece → List (ℝ × ℝ)
  | [] => []
  | p :: ps => (p.rate,1) :: endpointFactors ps

def prependFactor (r : ℝ) (t : ExpTerm) : ExpTerm :=
  { t with factors := (r,1) :: t.factors }

def clearedTerms : List LaplacePiece → List ExpTerm
  | [] => []
  | p :: ps =>
      ⟨p.leftNode, p.leftCoeff, endpointFactors ps⟩ ::
      ⟨p.rightNode, -p.rightCoeff, endpointFactors ps⟩ ::
      (clearedTerms ps).map (prependFactor p.rate)

theorem endpointFactors_length (ps : List LaplacePiece) :
    (endpointFactors ps).length = ps.length := by
  induction ps <;> simp_all [endpointFactors]

theorem endpointFactors_product (ps : List LaplacePiece) (k : ℕ) :
    ((endpointFactors ps).map (fun p => p.1 + p.2*(k:ℝ))).prod =
      commonDenominator ps k := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [endpointFactors, List.map_cons, List.prod_cons, one_mul,
        commonDenominator, ih]
      ring

theorem prependFactor_value (r : ℝ) (t : ExpTerm) (k : ℕ) :
    (prependFactor r t).value k = ((k:ℝ)+r) * t.value k := by
  simp only [prependFactor, ExpTerm.value, List.map_cons, List.prod_cons, one_mul]
  ring

theorem termSum_prependFactor (r : ℝ) (ts : List ExpTerm) (k : ℕ) :
    termSum (ts.map (prependFactor r)) k = ((k:ℝ)+r) * termSum ts k := by
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih =>
      simp only [List.map_cons, termSum, prependFactor_value, ih]
      ring

theorem commonDenominator_positive (ps : List LaplacePiece)
    (hpos : ∀ p ∈ ps, 0 < p.rate) (k : ℕ) :
    0 < commonDenominator ps k := by
  revert hpos
  induction ps with
  | nil => intro hpos; norm_num [commonDenominator]
  | cons p ps ih =>
      intro hpos
      have hp := hpos p (by simp)
      have hs := ih (fun p hp => hpos p (by simp [hp]))
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      exact mul_pos (by linarith) hs

/-- Denominator clearing is proved from the literal endpoint fractions. -/
theorem clearing_identity (ps : List LaplacePiece)
    (hpos : ∀ p ∈ ps, 0 < p.rate) (k : ℕ) :
    commonDenominator ps k * sampleSum ps k = termSum (clearedTerms ps) k := by
  revert hpos
  induction ps with
  | nil => intro hpos; simp [commonDenominator, sampleSum, clearedTerms, termSum]
  | cons p ps ih =>
      intro hpos
      have hp := hpos p (by simp)
      have hs := ih (fun p hp => hpos p (by simp [hp]))
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hden : (k:ℝ)+p.rate ≠ 0 := ne_of_gt (by linarith)
      simp only [clearedTerms, termSum]
      rw [termSum_prependFactor]
      simp only [ExpTerm.value, endpointFactors_product]
      rw [← hs]
      simp only [commonDenominator, sampleSum, LaplacePiece.sample]
      field_simp [hden]
      <;> ring

theorem clearedTerms_length (ps : List LaplacePiece) :
    (clearedTerms ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [clearedTerms, List.length_cons, List.length_map, ih]; omega

theorem clearedTerms_degree (ps : List LaplacePiece) :
    ∀ t ∈ clearedTerms ps, t.factors.length < ps.length := by
  induction ps with
  | nil => simp [clearedTerms]
  | cons p ps ih =>
      intro t ht
      simp only [clearedTerms, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | rfl | ⟨u,hu,rfl⟩
      · simp [endpointFactors_length]
      · simp [endpointFactors_length]
      · have hh := ih u hu
        simp only [prependFactor, List.length_cons]
        omega

/-- The first 8B² samples determine a signed endpoint profile with at most
2B edges. Neither a recurrence nor future sample equality is assumed. -/
theorem finite_laplace_zero (B : ℕ) (ps : List LaplacePiece)
    (hsize : ps.length ≤ 2*B) (hpos : ∀ p ∈ ps, 0 < p.rate)
    (hinit : ∀ k < 8*B*B, sampleSum ps k = 0) : sampleSum ps = 0 := by
  have hz : termSum (clearedTerms ps) = 0 :=
    bounded_endpoint_zero B ps.length (clearedTerms ps) hsize
      (by rw [clearedTerms_length]) (clearedTerms_degree ps)
      (fun k hk => by rw [← clearing_identity ps hpos k, hinit k hk, mul_zero])
  funext k
  have hh := congrFun hz k
  rw [← clearing_identity ps hpos k] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (ne_of_gt (commonDenominator_positive ps hpos k))

def negatePiece (p : LaplacePiece) : LaplacePiece :=
  { p with leftCoeff := -p.leftCoeff, rightCoeff := -p.rightCoeff }

theorem negatePiece_sample (p : LaplacePiece) (k : ℕ) :
    (negatePiece p).sample k = -p.sample k := by
  simp only [negatePiece, LaplacePiece.sample]
  ring

theorem sampleSum_append (ps qs : List LaplacePiece) (k : ℕ) :
    sampleSum (ps++qs) k = sampleSum ps k + sampleSum qs k := by
  induction ps with
  | nil => simp [sampleSum]
  | cons p ps ih => simp only [List.cons_append, sampleSum, ih]; ring

theorem sampleSum_negate (ps : List LaplacePiece) (k : ℕ) :
    sampleSum (ps.map negatePiece) k = -sampleSum ps k := by
  induction ps with
  | nil => simp [sampleSum]
  | cons p ps ih => simp only [List.map_cons, sampleSum, negatePiece_sample, ih]; ring

/-- Exact finite-to-infinite Laplace-sample determination for two unknown
edge families, each with the stated edge-count bound. -/
theorem finite_laplace_determination (B : ℕ) (ps qs : List LaplacePiece)
    (hp : ps.length ≤ B) (hq : qs.length ≤ B)
    (hpr : ∀ p ∈ ps, 0 < p.rate) (hqr : ∀ q ∈ qs, 0 < q.rate)
    (hinit : ∀ k < 8*B*B, sampleSum ps k = sampleSum qs k) :
    sampleSum ps = sampleSum qs := by
  have hsize : (ps ++ qs.map negatePiece).length ≤ 2*B := by
    simp only [List.length_append, List.length_map]
    omega
  have hpos : ∀ p ∈ ps ++ qs.map negatePiece, 0 < p.rate := by
    intro p hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hpr p hm
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact hqr q hq
  have hz := finite_laplace_zero B (ps ++ qs.map negatePiece) hsize hpos
    (fun k hk => by rw [sampleSum_append, sampleSum_negate, hinit k hk]; ring)
  funext k
  have hk := congrFun hz k
  rw [sampleSum_append, sampleSum_negate] at hk
  linarith

def pieceFromEdge (ν : ℝ) (e : ExpEdge) : LaplacePiece where
  rate := e.rate / ν
  leftCoeff := (e.amplitude/ν) * Real.exp (-e.rate*e.birth)
  leftNode := Real.exp (-ν*e.birth)
  rightCoeff := match e.death with
    | none => 0
    | some d => (e.amplitude/ν) * Real.exp (-e.rate*d)
  rightNode := match e.death with
    | none => 1
    | some d => Real.exp (-ν*d)

def edgeLaplaceIntegralFormula (ν : ℝ) (e : ExpEdge) (k : ℕ) : ℝ :=
  e.amplitude / (e.rate + ν*(k:ℝ)) *
    (Real.exp (-(e.rate+ν*(k:ℝ))*e.birth) -
      match e.death with
      | none => 0
      | some d => Real.exp (-(e.rate+ν*(k:ℝ))*d))

theorem endpoint_exponential_identity (ν κ t : ℝ) (k : ℕ) :
    Real.exp (-(κ+ν*(k:ℝ))*t) =
      Real.exp (-κ*t) * Real.exp (-ν*t)^k := by
  rw [show -(κ+ν*(k:ℝ))*t = -κ*t + (k:ℝ)*(-ν*t) by ring,
    Real.exp_add, Real.exp_natCast_mul]

/-- The rational endpoint sample is exactly the integrated exponential-edge
formula, including the infinite upper endpoint of the ancestral root stem. -/
theorem edge_sample_integral_formula (ν : ℝ) (e : ExpEdge)
    (hν : 0 < ν) (he : 0 < e.rate) (k : ℕ) :
    (pieceFromEdge ν e).sample k = edgeLaplaceIntegralFormula ν e k := by
  have hν0 : ν ≠ 0 := ne_of_gt hν
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hr : e.rate + ν*(k:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hn : (k:ℝ) + e.rate/ν ≠ 0 := ne_of_gt (by positivity)
  cases hd : e.death <;>
    simp only [pieceFromEdge, LaplacePiece.sample, edgeLaplaceIntegralFormula,
      hd, zero_mul, sub_zero, endpoint_exponential_identity]
  all_goals field_simp [hν0,hr,hn] <;> ring

def profileSamples (ν : ℝ) (es : List ExpEdge) : Sequence :=
  sampleSum (es.map (pieceFromEdge ν))

/-- Express an actual edge in mutation-time units U = νT. -/
def rescaledEdge (ν : ℝ) (e : ExpEdge) : ExpEdge where
  rate := e.rate / ν
  birth := ν * e.birth
  death := e.death.map (fun d => ν*d)
  amplitude := e.amplitude / ν

/-- A single unknown positive global mutation clock changes only the common
time unit. Its normalized actual endpoint samples are unchanged. -/
theorem rescaled_edge_sample (ν : ℝ) (e : ExpEdge) (hν : 0 < ν) (k : ℕ) :
    (pieceFromEdge 1 (rescaledEdge ν e)).sample k =
      (pieceFromEdge ν e).sample k := by
  have hc (t : ℝ) : (e.rate/ν) * (ν*t) = e.rate*t := by
    field_simp [ne_of_gt hν]
    <;> ring
  cases hd : e.death <;>
    simp [pieceFromEdge, rescaledEdge, LaplacePiece.sample, hd, neg_mul, hc]

/-- The finite determination theorem applies to the actual edge records of
the coalescent profile. Count includes every edge, including the root stem. -/
theorem finite_profile_laplace_extension (B : ℕ) (ν : ℝ)
    (es fs : List ExpEdge) (hν : 0 < ν)
    (he : es.length ≤ B) (hf : fs.length ≤ B)
    (her : ∀ e ∈ es, 0 < e.rate) (hfr : ∀ f ∈ fs, 0 < f.rate)
    (hinit : ∀ k < 8*B*B, profileSamples ν es k = profileSamples ν fs k) :
    profileSamples ν es = profileSamples ν fs := by
  apply finite_laplace_determination B (es.map (pieceFromEdge ν))
    (fs.map (pieceFromEdge ν)) (by simpa using he) (by simpa using hf)
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    exact div_pos (her e he) hν
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    exact div_pos (hfr f hf) hν
  · exact hinit

end SpectralRecovery.Sequence
