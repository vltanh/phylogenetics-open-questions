import Multilocus.Main

namespace MultilocusChallenge
open Multilocus MeasureTheory
open scoped BigOperators
local attribute [instance] Classical.propDecidable
variable {A B G : Type*} [Fintype A] [Fintype B] [MeasurableSpace G]

theorem l1_affinity (p q : Law A) : l1 p q ^ 2 ≤ 8 * (1 - affinity p q) := by
  exact Multilocus.l1_affinity p q

theorem l1_push_le (p q : Law A) (f : A → B) : l1 (pushLaw p f) (pushLaw q f) ≤ l1 p q := by
  exact Multilocus.l1_push_le p q f

theorem finite_code_bound {X C Θ : Type*} [Fintype X] [Fintype C]
    (p : Law X) (q : Θ → Law X) (bad : Θ → Prop) (code : X → C)
    (hp : ∀ x y, code x = code y → p.mass x = p.mass y)
    (hq : ∀ θ x y, code x = code y → (q θ).mass x = (q θ).mass y)
    (a R : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → affinity p (q θ) ≤ R) :
    a * eventMass p (fun x => ∃ θ, bad θ ∧ a ^ 2 * p.mass x ≤ (q θ).mass x)
      ≤ Fintype.card C * R := by
  exact Multilocus.finite_code_bound p q bad code hp hq a R ha hR hsep

theorem mass_eq_of_typeCode_eq {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j)) (n : J → ℕ)
    (x y : Data J A n) (h : typeCode n x = typeCode n y) :
    (dataLaw p n).mass x = (dataLaw p n).mass y := by
  exact Multilocus.mass_eq_of_typeCode_eq p n x y h

theorem card_code {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    Fintype.card (Code J A n) = typeCount A n := by
  exact Multilocus.card_code A n

theorem affinity_data {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p q : ∀ j, Law (A j)) (n : J → ℕ) :
    affinity (dataLaw p n) (dataLaw q n) = ∏ j, affinity (p j) (q j) ^ n j := by
  exact Multilocus.affinity_data p q n

theorem multilocus_affinity_bound {J Θ : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (n : J → ℕ)
    (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → (∏ j, affinity (p j) (q θ j) ^ n j) ≤ R) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤ (typeCount A n : ℝ) * R / a := by
  exact Multilocus.multilocus_affinity_bound p q bad n a R ha hR hsep

theorem multilocus_marginal_bound {J Θ B : Type*} [Fintype J] [Fintype B]
    {A : J → Type*} [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (f : ∀ j, A j → B)
    (n : J → ℕ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ θ, bad θ → ∀ j, δ ≤ l1 (pushLaw (p j) (f j)) (pushLaw (q θ j) (f j))) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount A n : ℝ) * (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  exact Multilocus.multilocus_marginal_bound p q bad f n a δ ha hδ hδ2 hgap

theorem typeCount_le_polynomial {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    typeCount A n ≤ ((∑ j, n j) + 1) ^ (∑ j, Fintype.card (A j)) := by
  exact Multilocus.typeCount_le_polynomial A n

theorem polynomial_geometric_limit (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) Filter.atTop (nhds 0) := by
  exact Multilocus.polynomial_geometric_limit d hr hr1

theorem integrated_first_site (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) (a : A) :
    (∑ y : Fin m → A, locusProb μ k m (a,y)) = ∫ g, (k g).mass a ∂μ := by
  exact Multilocus.integrated_first_site μ k hm m a

theorem integrated_push_first (μ : Measure G) [IsProbabilityMeasure μ]
    (k : G → Law A) (hm : ∀ a, AEStronglyMeasurable (fun g => (k g).mass a) μ)
    (m : ℕ) : pushLaw (integratedLaw μ k hm m) Prod.fst = siteLaw μ k hm := by
  exact Multilocus.integrated_push_first μ k hm m

theorem det_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℝ) (d : ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (hN : ∀ i j, |N i j| ≤ 1)
    (hMN : ∀ i j, |M i j - N i j| ≤ d) :
    |M.det - N.det| ≤ detConstant I * d := by
  exact Multilocus.det_lipschitz M N d hM hN hMN

theorem determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I) (hd : δ * detConstant I ≤ |(eventMatrix p events).det|)
    (hq : (eventMatrix q events).rank < Fintype.card I) : δ ≤ l1 p q := by
  exact Multilocus.determinant_gap p q events hc hd hq

theorem symmetry_separation {A : Type*} [Fintype A]
    (p q : Law A) (s t : Finset A)
    (hq : (∑ a ∈ s, q.mass a) = ∑ a ∈ t, q.mass a) :
    |(∑ a ∈ s, p.mass a) - ∑ a ∈ t, p.mass a| ≤ l1 p q := by
  exact Multilocus.symmetry_separation p q s t hq

theorem symmetry_determinant_separation {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) :
    |(eventMatrix p events₁).det - (eventMatrix p events₂).det| ≤ detConstant I * l1 p q := by
  exact Multilocus.symmetry_determinant_separation p q events₁ events₂ hq

theorem symmetry_determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I)
    (hd : δ * detConstant I ≤ |(eventMatrix p events₁).det - (eventMatrix p events₂).det|)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) : δ ≤ l1 p q := by
  exact Multilocus.symmetry_determinant_gap p q events₁ events₂ hc hd hq

theorem jc_pair_pruning (a b : ℝ) (i : Fin 4) :
    (∑ j, jcTransition a i j * jcTransition b i j) = 1 / 4 + 3 / 4 * (a * b) := by
  exact Multilocus.jc_pair_pruning a b i

theorem jc_pair_laplace {c : ℝ} (hc : 0 < c) (s : ℝ) :
    jcPairLaplace c s = c / (c + 2) * Real.exp (-2 * s) := by
  exact Multilocus.jc_pair_laplace hc s

theorem jc_agreement_integral {c : ℝ} (hc : 0 < c) (s : ℝ) (i : Fin 4) :
    (∫ u in Ioi (0 : ℝ), c * Real.exp (-c * u) *
      ∑ j, jcTransition (Real.exp (-(s + u))) i j *
        jcTransition (Real.exp (-(s + u))) i j) = jcAgreement c s := by
  exact Multilocus.jc_agreement_integral hc s i

theorem jc_agreement_gap {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    jcAgreement c s - jcAgreement c t =
      3 * c / (4 * (c + 2)) * (Real.exp (-2 * s) - Real.exp (-2 * t)) := by
  exact Multilocus.jc_agreement_gap hc s t

theorem jc_agreement_gap_pos {c s t : ℝ} (hc : 0 < c) (hst : s < t) :
    0 < jcAgreement c s - jcAgreement c t := by
  exact Multilocus.jc_agreement_gap_pos hc hst

theorem uniform_rank_gap {A I T Θ : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    [Fintype T] [Nonempty T] (p : Law A) (q : Θ → Law A) (which : Θ → T)
    (events : T → I → I → Finset A) (hc : 0 < detConstant I)
    (hp : ∀ t, (eventMatrix p (events t)).det ≠ 0)
    (hq : ∀ θ, (eventMatrix (q θ) (events (which θ))).rank < Fintype.card I) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ ∀ θ, δ ≤ l1 p (q θ) := by
  exact Multilocus.uniform_rank_gap p q which events hc hp hq

theorem integrated_rank_bound {G A I J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hc : 0 < detConstant I)
    (hcert : ∀ θ, bad θ → ∃ events : I → I → Finset A,
      δ * detConstant I ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
      (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < Fintype.card I) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  exact Multilocus.integrated_rank_bound μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hc hcert

theorem integrated_symmetry_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ → ∃ s t : Finset A,
      δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
        ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
      (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
        ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  exact Multilocus.integrated_symmetry_bound μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hcert

theorem integrated_certified_bound {G A J Θ : Type*} [MeasurableSpace G]
    [Fintype A] [Fintype J]
    (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
    (k₀ : G → Law A) (hm₀ : ∀ z, AEStronglyMeasurable (fun g => (k₀ g).mass z) μ₀)
    (μ : Θ → Measure G) [∀ θ, IsProbabilityMeasure (μ θ)]
    (k : Θ → G → Law A)
    (hm : ∀ θ z, AEStronglyMeasurable (fun g => (k θ g).mass z) (μ θ))
    (bad : Θ → Prop) (m n : J → ℕ) (a δ : ℝ)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hcert : ∀ θ, bad θ →
      (∃ s t : Finset A,
        δ ≤ |(∑ z ∈ s, (siteLaw μ₀ k₀ hm₀).mass z) -
          ∑ z ∈ t, (siteLaw μ₀ k₀ hm₀).mass z| ∧
        (∑ z ∈ s, (siteLaw (μ θ) (k θ) (hm θ)).mass z) =
          ∑ z ∈ t, (siteLaw (μ θ) (k θ) (hm θ)).mass z) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤ |(eventMatrix (siteLaw μ₀ k₀ hm₀) events).det| ∧
        (eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events).rank < r) ∨
      (∃ r : ℕ, 0 < r ∧ ∃ events₁ events₂ : Fin r → Fin r → Finset A,
        δ * ((r : ℝ) * r.factorial) ≤
          |(eventMatrix (siteLaw μ₀ k₀ hm₀) events₁).det -
            (eventMatrix (siteLaw μ₀ k₀ hm₀) events₂).det| ∧
        eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₁ =
          eventMatrix (siteLaw (μ θ) (k θ) (hm θ)) events₂)) :
    let p := fun j => integratedLaw μ₀ k₀ hm₀ (m j)
    let q := fun θ j => integratedLaw (μ θ) (k θ) (hm θ) (m j)
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount (fun j => Block A (m j)) n : ℝ) *
        (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  exact Multilocus.integrated_certified_bound μ₀ k₀ hm₀ μ k hm bad m n a δ ha hδ hδ2 hcert

theorem block_card {A : Type*} [Fintype A] (m : ℕ) :
    Fintype.card (Block A m) = Fintype.card A ^ (m + 1) := by
  exact Multilocus.block_card m

theorem log_tolerance_factor (T r : ℝ) (N : ℕ) (e : ℝ) :
    T * r ^ N / Real.exp (-e / 2) = T * r ^ N * Real.exp (e / 2) := by
  exact Multilocus.log_tolerance_factor T r N e

theorem exponential_envelope (T δ e : ℝ) (N : ℕ) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) :
    T * (1 - δ ^ 2 / 8) ^ N * Real.exp (e / 2) ≤
      T * Real.exp (-(N : ℝ) * δ ^ 2 / 8 + e / 2) := by
  exact Multilocus.exponential_envelope T δ e N hT hδ hδ2

theorem polynomial_exponential_envelope (d N : ℕ) (c : ℝ) (hc : 0 < c) :
    ((N : ℝ) + 1) ^ d * Real.exp (-2 * c * N) ≤
      ((d.factorial : ℝ) / c ^ d * Real.exp c) * Real.exp (-c * N) := by
  exact Multilocus.polynomial_exponential_envelope d N c hc

end MultilocusChallenge
