module
public import DiscoErrors.Certificate
public import DiscoErrors.Reduce
public import DiscoErrors.Path
public import DiscoErrors.Reroot
public import DiscoErrors.Raw
public import DiscoErrors.Normalized
public import DiscoErrors.Variance
public import DiscoErrors.Marks
public import DiscoErrors.Distance
public import DiscoErrors.Recovery
public import DiscoErrors.Concat
public section

namespace DiscoErrorsChallenge
open MeasureTheory Set Filter ProbabilityTheory DiscoErrors
open scoped Topology ENNReal

section
open DiscoErrors
theorem finalCover {A B : Type*} [DecidableEq A]
    (species : B → A) (T : DiscoErrors.Tree A) (G H : DiscoErrors.Tree B)
    (unique : (leaves T).Nodup) (gene : NoLoss species T G)
    (rooting : Relation.ReflTransGen RootStep G H) :
    speciesSet species (process species H).1 = speciesSet id T :=
  DiscoErrors.finalCover species T G H unique gene rooting
end

section
open DiscoErrors
theorem noLossRooting {A B : Type*} [DecidableEq A]
    (species : B → A) (T : DiscoErrors.Tree A) (G H : DiscoErrors.Tree B)
    (unique : (leaves T).Nodup) (gene : NoLoss species T G)
    (rooting : Relation.ReflTransGen RootStep G H) :
    (∃ out ∈ outputs species H, speciesSet species out = speciesSet id T) ∧
    ∀ out ∈ outputs species H,
      ((leaves out).map species).Nodup ∧ speciesSet species out ⊆ speciesSet id T ∧
      ∀ a b c d : A, [a,b,c,d].Nodup →
        a ∈ speciesSet species out → b ∈ speciesSet species out →
        c ∈ speciesSet species out → d ∈ speciesSet species out →
        (displays (mapTree species out) a b c d ↔ displays T a b c d) :=
  DiscoErrors.noLossRooting species T G H unique gene rooting
end

section
open DiscoErrors
theorem rawMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (D C B : Ω → ℝ)
    (intD : Integrable D μ) (intC : Integrable C μ) (intB : Integrable B μ)
    (good : ∀ z ∉ E, D z = C z) (bad : ∀ z ∈ E, -(B z) ≤ D z) :
    integralOn μ Eᶜ C - integralOn μ E B ≤ ∫ z, D z ∂μ :=
  DiscoErrors.rawMargin μ E measE D C B intD intC intB good bad
end

section
open DiscoErrors
theorem rawTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (D i))
    (indep : iIndepFun (fun i z => D i z) μ)
    (b δ : ℝ) (cap : 0 < b) (margin : 0 < δ)
    (bounded : ∀ i z, |D i z| ≤ b) (means : ∀ i, δ ≤ ∫ z, D i z ∂μ) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤
      Real.exp (-((m : ℝ)*δ^2)/(2*b^2)) :=
  DiscoErrors.rawTail μ m positiveM D meas indep b δ cap margin bounded means
end

section
open DiscoErrors
theorem smallLossMargin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Set Ω) (measM : MeasurableSet M)
    (D B : Ω → ℝ) (intD : Integrable D μ) (intB : Integrable B μ)
    (sound : ∀ z ∉ M, 1 ≤ D z) (loss : ∀ z ∈ M, -(B z) ≤ D z)
    («λ» u H : ℝ) (n : ℕ)
    (bound : integralOn μ M (fun z => 1+B z) ≤ 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H)) :
    1 - 2*u*(n:ℝ)*H*Real.exp (2*«λ»*H) ≤ ∫ z, D z ∂μ :=
  DiscoErrors.smallLossMargin μ M measM D B intD intB sound loss «λ» u H n bound
end

section
open DiscoErrors
theorem internodeTransfer (K K' S S' R β : ℝ)
    (positive : β < K) (nonnegative : 0 ≤ R)
    (dmin : 0 ≤ S/K) (dmax : S/K ≤ R)
    (den : |K'-K| ≤ β) (centered : |(S'-S)-(S/K)*(K'-K)| ≤ 2*R*β) :
    |S'/K' - S/K| ≤ 2*R*β/(K-β) :=
  DiscoErrors.internodeTransfer K K' S S' R β positive nonnegative dmin dmax den centered
end

section
open DiscoErrors
theorem normalizedTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (G E : Fin m → Ω → Bool)
    (meas : ∀ i, Measurable (fun z => (G i z, E i z)))
    (indep : iIndepFun (fun i z => (G i z, E i z)) μ)
    (disjoint : ∀ i z, G i z = true → E i z = false)
    (g e : ℝ) (nonneg : 0 ≤ e) (margin : e < g) (mass : g+e ≤ 1)
    (good : ∀ i, (μ {z | G i z = true}).toReal = g)
    (bad : ∀ i, (μ {z | E i z = true}).toReal = e) :
    (μ {z | (∑ i, (if G i z then (1 : ℤ) else if E i z then -1 else 0)) ≤ 0}).toReal
      ≤ (1 - (Real.sqrt g - Real.sqrt e)^2)^m :=
  DiscoErrors.normalizedTail μ m G E meas indep disjoint g e nonneg margin mass good bad
end

section
open DiscoErrors
theorem rawVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (positiveM : 0 < m)
    (D : Fin m → Ω → ℝ) (square : ∀ i, MemLp (D i) 2 μ)
    (indep : iIndepFun D μ) (V δ : ℝ) (margin : 0 < δ)
    (means : ∀ i, δ ≤ ∫ z, D i z ∂μ)
    (second : ∀ i, (∫ z, D i z ^ 2 ∂μ) ≤ V) :
    (μ {z | (∑ i, D i z) ≤ 0}).toReal ≤ V / ((m : ℝ) * δ ^ 2) :=
  DiscoErrors.rawVariance μ m positiveM D square indep V δ margin means second
end

section
open DiscoErrors
theorem mark_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (a : Fin n) (N : Fin n → Ω → ℝ)
    (Z : Ω → ℝ) (L U : ℝ) (hu : 0 ≤ U)
    (meas : AEMeasurable Z μ)
    (hazard : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ U * ∑ x, N x ω)
    (one : ∀ x, ∀ᵐ ω ∂μ, 1 ≤ N x ω)
    (int : ∀ x, Integrable (N x) μ)
    (sqInt : ∀ x, Integrable (fun ω => N x ω ^ 2) μ)
    (mean : ∀ x, (∫ ω, N x ω ∂μ) ≤ Real.exp L)
    (second : ∀ x, (∫ ω, N x ω ^ 2 ∂μ) ≤ 2 * Real.exp L ^ 2 - Real.exp L) :
    let M := Real.exp L
    (∫ ω, (1 + N a ω) * (1 - Real.exp (-Z ω)) ∂μ) ≤
      (1 + M) * (1 - Real.exp (-(2 * U * n * M ^ 2 / (1 + M)))) ∧
    (∫ ω, 1 - Real.exp (-Z ω) ∂μ) ≤ 1 - Real.exp (-(U * n * M)) :=
  DiscoErrors.mark_budget μ n a N Z L U hu meas hazard one int sqInt mean second
end

section
open DiscoErrors
theorem conditional_mark {Ω : Type*} (ℱ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (sub : ℱ ≤ mΩ)
    (A : Set Ω) (measA : MeasurableSet A) (Z W : Ω → ℝ)
    (measW : StronglyMeasurable[ℱ] W) (intW : Integrable W μ)
    (law : μ[A.indicator (fun _ => (1 : ℝ)) | ℱ] =ᵐ[μ] fun ω => 1 - Real.exp (-Z ω)) :
    integralOn μ A W = ∫ ω, W ω * (1 - Real.exp (-Z ω)) ∂μ :=
  DiscoErrors.conditional_mark ℱ μ sub A measA Z W measW intW law
end

section
open DiscoErrors
theorem mark_probability {Ω : Type*} (ℱ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sub : ℱ ≤ mΩ)
    (A : Set Ω) (measA : MeasurableSet A) (n : ℕ) (a : Fin n)
    (N : Fin n → Ω → ℝ) (Z : Ω → ℝ) (L U : ℝ) (hu : 0 ≤ U)
    (meas : AEMeasurable Z μ) (measN : StronglyMeasurable[ℱ] (N a))
    (law : μ[A.indicator (fun _ => (1 : ℝ)) | ℱ] =ᵐ[μ] fun ω => 1 - Real.exp (-Z ω))
    (hazard : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ U * ∑ x, N x ω)
    (one : ∀ x, ∀ᵐ ω ∂μ, 1 ≤ N x ω)
    (int : ∀ x, Integrable (N x) μ)
    (sqInt : ∀ x, Integrable (fun ω => N x ω ^ 2) μ)
    (mean : ∀ x, (∫ ω, N x ω ∂μ) ≤ Real.exp L)
    (second : ∀ x, (∫ ω, N x ω ^ 2 ∂μ) ≤ 2 * Real.exp L ^ 2 - Real.exp L) :
    let M := Real.exp L
    integralOn μ A (fun ω => 1 + N a ω) ≤
      (1 + M) * (1 - Real.exp (-(2 * U * n * M ^ 2 / (1 + M)))) ∧
    (μ A).toReal ≤ 1 - Real.exp (-(U * n * M)) :=
  DiscoErrors.mark_probability ℱ μ sub A measA n a N Z L U hu meas measN law hazard one int sqInt mean second
end

section
open DiscoErrors
theorem internodeSharp (K K' S S' C A R β : ℝ) (hR : 0 ≤ R) (margin : β < K)
    (ha : 0 ≤ A ∧ A ≤ R*C)
    (hk : 0 ≤ K-C ∧ K-C ≤ β) (hk' : 0 ≤ K'-C ∧ K'-C ≤ β)
    (hs : 0 ≤ S-A ∧ S-A ≤ R*(K-C)) (hs' : 0 ≤ S'-A ∧ S'-A ≤ R*(K'-C)) :
    K - β ≤ K' ∧ 0 < K' ∧ |S'/K' - S/K| ≤ R*β / max K K' :=
  DiscoErrors.internodeSharp K K' S S' C A R β hR margin ha hk hk' hs hs'
end

section
open DiscoErrors
theorem internodePopulation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (K K' S S' B : Ω → ℝ)
    (R β : ℝ) (hR : 0 ≤ R)
    (ik : Integrable K μ) (ik' : Integrable K' μ)
    (is : Integrable S μ) (is' : Integrable S' μ) (ib : IntegrableOn B E μ)
    (oracle : ∀ᵐ z ∂μ, 0 ≤ K z ∧ 0 ≤ S z ∧ S z ≤ R*K z)
    (observed : ∀ᵐ z ∂μ, 0 ≤ K' z ∧ 0 ≤ S' z ∧ S' z ≤ R*K' z)
    (good : ∀ᵐ z ∂μ, z ∉ E → K z = K' z ∧ S z = S' z)
    (bad : ∀ᵐ z ∂μ, z ∈ E → K z ≤ B z ∧ K' z ≤ B z)
    (error : integralOn μ E B ≤ β) (margin : β < ∫ z, K z ∂μ) :
    let k := ∫ z, K z ∂μ
    let k' := ∫ z, K' z ∂μ
    let s := ∫ z, S z ∂μ
    let s' := ∫ z, S' z ∂μ
    k - β ≤ k' ∧ 0 < k' ∧ |s'/k' - s/k| ≤ R*β / max k k' :=
  DiscoErrors.internodePopulation μ E measE K K' S S' B R β hR ik ik' is is' ib oracle observed good bad error margin
end

section
open DiscoErrors
theorem internodeConcentration {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m) (Y X : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (fun z => (Y i z, X i z)))
    (indep : iIndepFun (fun i z => (Y i z, X i z)) μ)
    (R b κ ε d d₀ ρ : ℝ) (hb : 0 < b) (hk : 0 < κ) (he : 0 < ε)
    (hd : 0 ≤ d ∧ d ≤ R) (bias : |d - d₀| ≤ ρ)
    (bounded : ∀ i, ∀ᵐ z ∂μ, 0 ≤ Y i z ∧ Y i z ≤ b ∧ 0 ≤ X i z ∧ X i z ≤ R*Y i z)
    (counts : ∀ i, κ ≤ ∫ z, Y i z ∂μ)
    (means : ∀ i, (∫ z, X i z ∂μ) = d*(∫ z, Y i z ∂μ)) :
    (μ {z | (∑ i, Y i z) ≤ 0 ∨ ρ + ε ≤ |(∑ i, X i z) / (∑ i, Y i z) - d₀|}).toReal ≤
      2 * Real.exp (-((m:ℝ)*(ε*κ)^2)/(2*((R+ε)*b)^2)) :=
  DiscoErrors.internodeConcentration μ m hm Y X meas indep R b κ ε d d₀ ρ hb hk he hd bias bounded counts means
end

section
open DiscoErrors
theorem iidContrasts {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → ℕ → Ω → ℝ)
    (hint : ∀ i, Integrable (X i 0) μ)
    (hind : ∀ i, Pairwise (fun j k => IndepFun (X i j) (X i k) μ))
    (hid : ∀ i j, IdentDistrib (X i j) (X i 0) μ μ)
    (pos : ∀ i, 0 < ∫ ω, X i 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i, ∀ D : ℕ → ℝ, (∀ j < m, X i j ω ≤ D j) →
        0 < ∑ j ∈ Finset.range m, D j :=
  DiscoErrors.iidContrasts μ X hint hind hid pos
end

section
open DiscoErrors
theorem uniqueScore {ι q : Type*} [Fintype ι] (vote : ι → q → ℝ) (truth alt : ι → q)
    (margin : ∀ i r, r ≠ truth i → vote i r < vote i (truth i)) (diff : alt ≠ truth) :
    (∑ i, vote i (alt i)) < ∑ i, vote i (truth i) :=
  DiscoErrors.uniqueScore vote truth alt margin diff
end

section
open DiscoErrors
theorem cleanBias (p M R d K S : ℝ) (hp : 0 < p) (hk : p ≤ K) (cap : K ≤ M)
    (hd : 0 ≤ d) (hr : d ≤ R) (lo : p*d ≤ S) (hi : S-p*d ≤ R*(K-p)) :
    |S/K-d| ≤ R*(1-p/M) :=
  DiscoErrors.cleanBias p M R d K S hp hk cap hd hr lo hi
end

section
open DiscoErrors
theorem concatTransfer {ι : Type*} [Fintype ι] (P Q G H : ι → ℝ) (p u v d : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hP : ∀ i, p ≤ P i)
    (hQ : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1) (hG : ∀ i, 0 ≤ G i) (hu : u < 1)
    (lower : ∀ i, (1-u)*G i ≤ H i) (upper : ∑ i, H i ≤ ∑ i, G i + v)
    (gap : (∀ i, 0 < G i → 0 < Q i) →
      d ≤ ∑ i, G i * (Real.log (P i) - Real.log (Q i)))
    (margin : (u * ∑ i, G i + v) * Real.log (1/p) < (1-u)*d) :
    (∃ i, 0 < H i ∧ Q i = 0) ∨
      ∑ i, H i * Real.log (Q i) < ∑ i, H i * Real.log (P i) :=
  DiscoErrors.concatTransfer P Q G H p u v d hp hp1 hP hQ hG hu lower upper gap margin
end

section
open DiscoErrors
theorem concatPinsker {ι : Type*} [Fintype ι] (P Q : ι → ℝ)
    (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (sp : ∑ i, P i = 1) (sq : ∑ i, Q i = 1) :
    (∑ i, |P i - Q i|)^2 / 2 ≤ ∑ i, P i * (Real.log (P i) - Real.log (Q i)) :=
  DiscoErrors.concatPinsker P Q hp hq sp sq
end

section
open DiscoErrors
theorem concatSeparation {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ j, Fintype (ι j)]
    (P Q : ∀ j, ι j → ℝ) (G : κ → ℝ) (C : Finset κ) (D : ℝ)
    (hp : ∀ j i, 0 < P j i) (sp : ∀ j, ∑ i, P j i = 1) (sq : ∀ j, ∑ i, Q j i = 1)
    (hG : ∀ j, 0 ≤ G j) (hD : 0 ≤ D)
    (sep : ∀ j ∈ C, D ≤ ∑ i, |P j i - Q j i|)
    (hq : ∀ z : Σ j, ι j, 0 < G z.1 * P z.1 z.2 → 0 < Q z.1 z.2) :
    (∑ j ∈ C, G j) * (D^2/2) ≤ ∑ z : Σ j, ι j, G z.1 * P z.1 z.2 *
      (Real.log (P z.1 z.2) - Real.log (Q z.1 z.2)) :=
  DiscoErrors.concatSeparation P Q G C D hp sp sq hG hD sep hq
end

end DiscoErrorsChallenge
