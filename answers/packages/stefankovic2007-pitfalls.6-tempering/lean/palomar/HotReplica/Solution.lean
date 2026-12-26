module
public import HotReplica.Refresh
public section

namespace HotReplicaChallenge
open HotReplica MeasureTheory Set
open scoped Classical
theorem fifteen_distinct_encodings :
    (Finset.univ.image cherries).card = 15 :=
  HotReplica.fifteen_distinct_encodings

theorem peak_cherries :
    cherries peakOne = {{1, 2}, {3, 4}} ∧
    cherries peakTwo = {{1, 4}, {2, 3}} :=
  HotReplica.peak_cherries

theorem peaks_not_adjacent :
    peakOne ≠ peakTwo ∧ ¬ adjacent5 peakOne peakTwo ∧ ¬ adjacent5 peakTwo peakOne :=
  HotReplica.peaks_not_adjacent

set_option maxHeartbeats 1200000 in
theorem paths : ∀ s t : Tree5, ∃ u v, hop s u ∧ hop u v ∧ hop v t :=
  HotReplica.paths

theorem temperature_resource_bound {d t c x : ℝ}
    (hlow : 1 / 2 - t * c * Real.exp (-x) ≤ d) (hclose : d ≤ 1 / 4) :
    x ≤ Real.log (4 * t * c) :=
  HotReplica.temperature_resource_bound hlow hclose

theorem band {S : Type*} [Fintype S] (p f z : S → ℝ) {e : ℝ}
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ s, z s ≤ 0) :
    (1+e)*score p z ≤ score f z ∧ score f z ≤ (1-e)*score p z :=
  HotReplica.band p f z freq hz

theorem tolerance {L U : ℝ} (gap : U < L) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 0 < (1+e)*L - (1-e)*U :=
  HotReplica.tolerance gap

theorem ratio {X S : Type*} [MeasurableSpace X] [Fintype S]
    (m : Measure X) (q : X → ℝ) (z : X → S → ℝ) (p f : S → ℝ)
    {A D C : Set X} {L U e N beta K Z : ℝ} (hN : 0 ≤ N) (he : 0 ≤ e) (he' : e ≤ 1)
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ x s, z x s ≤ 0)
    (low : ∀ x ∈ D, L ≤ score p (z x)) (high : ∀ x ∈ C, score p (z x) ≤ U)
    (hbeta : 0 ≤ beta) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (sub : D ⊆ A) (hq : ∀ x, 0 ≤ q x)
    (hqD : IntegrableOn q D m) (hqC : IntegrableOn q C m)
    (hf : Integrable (fun x => Real.exp (beta * (N * score f (z x))) * q x) m)
    (hp : 0 < ∫ x in D, q x ∂m)
    (hK : (∫ x in C, q x ∂m) / (∫ x in D, q x ∂m) ≤ K) (hZ : 0 < Z) :
    0 < temperedMass m (fun x => N * score f (z x)) q beta A / Z ∧
    temperedMass m (fun x => N * score f (z x)) q beta C / Z ≤
      K * Real.exp (-beta * (N * ((1+e)*L - (1-e)*U))) *
        (temperedMass m (fun x => N * score f (z x)) q beta A / Z) :=
  HotReplica.ratio m q z p f hN he he' freq hz low high hbeta hD hC sub hq hqD hqC hf hp hK hZ

theorem barrier {X S W I : Type*} [MeasurableSpace X] [Fintype S] [MeasurableSpace W]
    [Fintype I] [DecidableEq I]
    (top : X → Tree5) (A : Tree5 → Set X) (C : Set X) (peak : Tree5 → Prop)
    (ha : ∀ t x, x ∈ A t ↔ top x = t)
    (hc : ∀ x, x ∈ C ↔ top x ≠ peakOne ∧ top x ≠ peakTwo)
    (hpeak : ∀ t, peak t ↔ t = peakOne ∨ t = peakTwo)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)] (Y : ℕ → W → I → X)
    (hA : ∀ t, MeasurableSet (A t)) (hC : MeasurableSet C)
    (hY : ∀ n, Measurable (Y n)) (hlaw : ∀ n, μ.map (Y n) = Measure.pi ν)
    (hmove : ∀ ω n, replicaStep (move top) (Y n ω) (Y (n+1) ω))
    (m : Measure X) (q : I → X → ℝ) (z : X → S → ℝ) (p f : S → ℝ)
    (D : Tree5 → Set X) (beta Z : I → ℝ)
    {L U e N b K : ℝ} (hN : 0 ≤ N) (he : 0 ≤ e) (he' : e ≤ 1)
    (freq : ∀ s, (1-e)*p s ≤ f s ∧ f s ≤ (1+e)*p s) (hz : ∀ x s, z x s ≤ 0)
    (low : ∀ t, peak t → ∀ x ∈ D t, L ≤ score p (z x))
    (high : ∀ x ∈ C, score p (z x) ≤ U)
    (gap : 0 < (1+e)*L - (1-e)*U)
    (hb : 0 ≤ b) (hbeta : ∀ i, b ≤ beta i)
    (hD : ∀ t, peak t → MeasurableSet (D t)) (sub : ∀ t, peak t → D t ⊆ A t)
    (hq : ∀ i x, 0 ≤ q i x) (hint : ∀ i, Integrable (q i) m)
    (hf : ∀ i, Integrable (fun x => Real.exp (beta i * (N * score f (z x))) * q i x) m)
    (hp : ∀ i t, peak t → 0 < ∫ x in D t, q i x ∂m)
    (hK : ∀ i t, peak t → (∫ x in C, q i x ∂m) / (∫ x in D t, q i x ∂m) ≤ K)
    (Kpos : 0 ≤ K) (hZ : ∀ i, 0 < Z i)
    (law : ∀ i E, MeasurableSet E → (ν i).real E =
      temperedMass m (fun x => N * score f (z x)) (q i) (beta i) E / Z i)
    (cold : I) :
    ∃ t, peak t ∧ ∀ n : ℕ,
      1 / 2 - (n : ℝ) * (Fintype.card I : ℝ) * K *
        Real.exp (-b * (N * ((1+e)*L - (1-e)*U))) ≤
      conditionalEvent μ (atTime Y (allIn (A t)) 0)
        (atTime Y {x | x cold ∈ A t} n) - (ν cold).real (A t) :=
  HotReplica.barrier top A C peak ha hc hpeak μ ν Y hA hC hY hlaw hmove m q z p f D beta Z hN he he' freq hz low high gap hb hbeta hD sub hq hint hf hp hK Kpos hZ law cold

theorem acceptance {a x y : ℝ} (ha : 0 ≤ a) (hx : x ≤ 0) (hy : y ≤ 0) :
    Real.exp (a * y) ≤ accept a x y :=
  HotReplica.acceptance ha hx hy

theorem bridge {b beta x u v y z D : ℝ}
    (hb : 0 ≤ b) (hbeta : b ≤ beta) (hx : x ≤ 0) (hz : z ≤ 0)
    (hu : -D ≤ u ∧ u ≤ 0) (hv : -D ≤ v ∧ v ≤ 0) (hy : y ≤ 0) :
    Real.exp (-(2*b*D)) * Real.exp (beta*y) ≤
      accept b x u * accept b u v * accept b v y * accept (beta-b) z y :=
  HotReplica.bridge hb hbeta hx hz hu hv hy

theorem volume {N : ℕ} {r : ℝ} (hr' : r ≤ 1)
    (h : 14 * (N : ℝ) * r ≤ 1) : (1 / 2 : ℝ) ≤ (1-r)^(7*N) :=
  HotReplica.volume hr' h

theorem normalizer {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (w : X → ℝ) (U : Set X) {r : ℝ} (hU : MeasurableSet U)
    (hw : Integrable w m) (hn : ∀ x, 0 ≤ w x)
    (mass : r^7 / 15 ≤ m.real U) (near : ∀ x ∈ U, 1 / 2 ≤ w x) :
    r^7 / 30 ≤ ∫ x, w x ∂m :=
  HotReplica.normalizer m w U hU hw hn mass near

variable {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem telescope (H : J → V →ₗ[ℝ] V)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (l : List J) (f : V) :
    ‖f‖^2 - ‖l.foldr (fun i x => H i x) f‖^2 ≤
      (l.map (fun i => ‖f - H i f‖^2)).sum :=
  HotReplica.telescope H decomp comm l f

theorem contract (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (f : V) : ‖B f‖ ≤ contractionFactor e l.length * ‖f‖ :=
  HotReplica.contract H B l non he decomp comm erase res f

theorem discard {k : ℕ} {e : ℝ}
    (he' : e ≤ 1) (E : ℕ → ℝ)
    (start : E 0 ≤ k) (step : ∀ n, E (n+1) ≤ (1-e) * E n)
    (n : ℕ) : E n ≤ (1-e)^n * k :=
  HotReplica.discard he' E start step n

theorem proposalBound {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    {k T : ℕ} (good : Set W) (hit : (Fin k → Fin T) → (Fin k → Tree5) → Set W)
    (mass : (Fin k → Tree5) → ℝ) (non : ∀ t, 0 ≤ mass t)
    (cover : ∀ x ∈ good, ∃ a t, Function.Injective a ∧ x ∈ hit a t)
    (iid : ∀ a t, Function.Injective a → μ.real (hit a t) ≤ mass t) :
    μ.real good ≤ (T : ℝ)^k * ∑ t, mass t :=
  HotReplica.proposalBound μ good hit mass non cover iid

theorem rate {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (f : V) (norm : ‖f‖ ≤ 1) (n : ℕ) :
    ‖(B^[n]) f‖ ≤ Real.exp (-(n : ℝ) * (e / (2*l.length))) :=
  HotReplica.rate H B l non he decomp comm erase res f norm n

theorem bias {X : Type*} [MeasurableSpace X] (π μ ρ : Measure X)
    [IsProbabilityMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (f : X → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1)
    {M : ℝ} (pos : 0 ≤ M) (warm : μ ≤ ENNReal.ofReal M • π)
    (part : μ.real univ ≤ 1) (bad : ρ.real univ ≤ 1/8)
    (small : M * (∫ x, (f x)^2 ∂π) ≤ 1/64) :
    |∫ x, f x ∂(μ + ρ)| ≤ 1/4 :=
  HotReplica.bias π μ ρ f mf hf pos warm part bad small

theorem shrink {N : ℕ} {F : Type*} [Fintype F] {r : ℝ} (hr : r ≤ 1)
    (h : 14 * (N : ℝ) * r ≤ 1)
    (a b : F → Fin (7*N) → ℝ) (pos : ∀ i j, 0 ≤ a i j)
    (line : ∀ i j, (1-r)*a i j ≤ b i j) :
    (1 / 2 : ℝ) * (∑ i, ∏ j, a i j) ≤ ∑ i, ∏ j, b i j :=
  HotReplica.shrink hr h a b pos line

theorem erasure {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : X → ℝ) {old e : ℝ}
    (he : 0 ≤ e) (ia : Integrable a P) (iq : Integrable a Q)
    (mono : ∀ᵐ x ∂P, a x ≤ old)
    (lower : ENNReal.ofReal e • Q ≤ P)
    (drop : (∫ x, a x ∂Q) ≤ old-1) :
    (∫ x, a x ∂P) ≤ old - e :=
  HotReplica.erasure P Q a he ia iq mono lower drop

theorem upper {X J V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π μ ρ : Measure X) [IsProbabilityMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (H : J → V →ₗ[ℝ] V) (B : V → V) (l : List J) {e M : ℝ}
    (non : 0 < l.length) (he : 0 < e)
    (decomp : ∀ i f, ‖H i f‖^2 + ‖f - H i f‖^2 = ‖f‖^2)
    (comm : ∀ i j f, H i (H j f) = H j (H i f))
    (erase : ∀ f, l.foldr (fun i x => H i x) f = 0)
    (res : ∀ i f, ‖B f - e • H i f‖ ≤ (1-e) * ‖f‖)
    (pos : 0 < M) (warm : μ ≤ ENNReal.ofReal M • π)
    (part : μ.real univ ≤ 1) (bad : ρ.real univ ≤ 1/8)
    (n : ℕ) (enough : Real.log (64*M) ≤ n * (e / (l.length : ℝ)))
    (v : V) (norm : ‖v‖ ≤ 1) (f : X → ℝ) (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1)
    (model : (∫ x, (f x)^2 ∂π) = ‖(B^[n]) v‖^2) :
    |∫ x, f x ∂(μ + ρ)| ≤ 1/4 :=
  HotReplica.upper π μ ρ H B l non he decomp comm erase res pos warm part bad n enough v norm f mf hf model

theorem refresh {X : Type*} [MeasurableSpace X] (m : Measure X)
    (E : Set X) (hE : MeasurableSet E)
    (u v y r s t F : X → ℝ)
    {b beta x z D Z W c a P Q : ℝ}
    (hb : 0 ≤ b) (hbeta : b ≤ beta) (hx : x ≤ 0) (hz : z ≤ 0)
    (hu : ∀ i, -D ≤ u i ∧ u i ≤ 0) (hv : ∀ i, -D ≤ v i ∧ v i ≤ 0)
    (hy : ∀ i, y i ≤ 0) (hr : ∀ i, -D ≤ r i ∧ r i ≤ 0)
    (hs : ∀ i, -D ≤ s i ∧ s i ≤ 0) (ht : ∀ i, t i ≤ 0)
    (rule : ∀ i, F i =
      (accept b x (u i) * accept b (u i) (v i) * accept b (v i) (y i) *
        accept (beta-b) z (y i)) *
      (accept b z (r i) * accept b (r i) (s i) * accept b (s i) (t i)))
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hZ : a ≤ Z) (hW : a ≤ W) (hq : 0 ≤ Q)
    (int : IntegrableOn F E m)
    (iw : IntegrableOn (fun i => Real.exp (beta*y i)*Real.exp (b*t i)) E m)
    (heat : Z * W * Q = ∫ i in E, Real.exp (beta*y i)*Real.exp (b*t i) ∂m)
    (schedule : c * (∫ i in E, F i ∂m) ≤ P) :
    c * Real.exp (-(4*b*D)) * a^2 * Q ≤ P :=
  HotReplica.refresh m E hE u v y r s t F hb hbeta hx hz hu hv hy hr hs ht rule hc ha hZ hW hq int iw heat schedule

end HotReplicaChallenge
