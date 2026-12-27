module
public import CalibratedInduced.Main
public section

namespace CalibratedInducedChallenge
open Finset
open scoped Classical

section
open CalibratedInduced
theorem additive_gap {Mask Edge : Type*} [Fintype Mask] [Fintype Edge]
    (a b : Mask → ℝ) (length : Mask → Edge → ℝ) (cut : Mask → Edge → ColourTree)
    (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) (hl : ∀ s e, b s ≤ length s e)
    (hr : ∀ s e, (cut s e).hasRed) :
    let gap := fun s => ∑ e, length s e * ((cut s e).splitScore - 1)
    splitDeficit a b (fun s => ∃ e, ¬(cut s e).displayed) ≤ ∑ s, a s * gap s ∧
    ((∑ s, a s * gap s) = 0 ↔ ∀ s e, (cut s e).displayed) :=
  CalibratedInduced.additive_gap a b length cut ha hb hl hr
end

section
open CalibratedInduced
theorem exact_calibration {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention : Mask → Gene → ℝ)
    (supportMean coefficient : Mask → Gene → Edge → ℝ)
    (hpos : ∀ s g e, 0 < retention s g ∧ 0 < supportMean s g e) :
    correctedPopulation reference geneLaw retention retention supportMean supportMean coefficient =
      referencePopulation reference geneLaw coefficient :=
  CalibratedInduced.exact_calibration reference geneLaw retention supportMean coefficient hpos
end

section
open CalibratedInduced
theorem approximate_calibration {Mask Gene Edge : Type*} [Fintype Mask] [Fintype Gene] [Fintype Edge]
    (reference : Mask → ℝ) (geneLaw retention retentionFit : Mask → Gene → ℝ)
    (supportMean supportFit coefficient : Mask → Gene → Edge → ℝ)
    (bound : Mask → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (href : ∀ s, 0 ≤ reference s) (hLaw : ∀ s, isLaw (geneLaw s))
    (hratio : ∀ s g e,
      |retention s g * supportMean s g e / (retentionFit s g * supportFit s g e) - 1| ≤ η)
    (hbound : ∀ s g, (∑ e, |coefficient s g e|) ≤ bound s) :
    |correctedPopulation reference geneLaw retention retentionFit supportMean supportFit coefficient -
      referencePopulation reference geneLaw coefficient| ≤ η * ∑ s, reference s * bound s :=
  CalibratedInduced.approximate_calibration reference geneLaw retention retentionFit supportMean supportFit coefficient bound η hη href hLaw hratio hbound
end

section
open CalibratedInduced
theorem quartet_coverage {Mask : Type*} [Fintype Mask]
    (a t : Mask → ℝ) (p w common signal : Mask → Quartet → ℝ)
    (truth call : Mask → Quartet) (ha : ∀ s, 0 < a s) (ht : ∀ s, 0 < t s)
    (hsym : ∀ s i j, common s i = common s j)
    (hmix : ∀ s r, p s r * w s r = common s r + t s * signal s r)
    (hgap : ∀ s r, r ≠ truth s → signal s r < signal s (truth s)) :
    let value := fun pred : Mask → Quartet => ∑ s, a s * quartetScore (p s) (w s) (pred s)
    value truth ≤ value call ∧ (value truth = value call ↔ truth = call) :=
  CalibratedInduced.quartet_coverage a t p w common signal truth call ha ht hsym hmix hgap
end

section
open CalibratedInduced
theorem estimated_quartet_risk {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ : ℝ) (hΓ : 0 < Γ)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ 1/2)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-2 * L * Γ^2) :=
  CalibratedInduced.estimated_quartet_risk law hlaw score truth L Γ hΓ hbound hgap
end

section
open CalibratedInduced
theorem fork_score (U V : ColourTree) :
    (ColourTree.fork U V).splitScore = U.splitScore + V.splitScore - U.redMass * V.redMass :=
  CalibratedInduced.fork_score U V
end

section
open CalibratedInduced
theorem split_dichotomy (T : ColourTree) (red : T.hasRed) :
    1 ≤ T.splitScore ∧ T.splitScore ≤ ((T.leaves : ℝ)+1)/2 ∧
    (T.displayed → T.splitScore = 1) ∧ (¬ T.displayed → 3/2 ≤ T.splitScore) :=
  CalibratedInduced.split_dichotomy T red
end

section
open CalibratedInduced
theorem finite_sample {Ω Candidate : Type*} [Fintype Ω] [Fintype Candidate]
    (law : Ω → ℝ) (hlaw : isLaw law) (score : Candidate → Ω → ℝ)
    (truth : Candidate) (L : ℕ) (Γ R : ℝ) (hΓ : 0 < Γ) (hR : 0 < R)
    (hbound : ∀ c ω, |score c ω - score truth ω| ≤ R)
    (hgap : ∀ c, c ≠ truth → Γ ≤ ∑ ω, law ω * (score c ω - score truth ω)) :
    errorMass law score truth L ≤
      ((Fintype.card Candidate : ℝ)-1) * Real.exp (-(L : ℝ) * Γ^2 / (2*R^2)) :=
  CalibratedInduced.finite_sample law hlaw score truth L Γ R hΓ hR hbound hgap
end

section
open CalibratedInduced
theorem jc_informative_gap (a b c d h : ℝ)
    (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hc : 0 < c ∧ c ≤ 1) (hd : 0 < d ∧ d ≤ 1)
    (hh : 0 ≤ h ∧ h < 1) (hsign : 0 ≤ (a - d) * (b - c)) :
    let K (u : ℝ) (i x : Fin 4) := (if i = x then u else 0) + (1-u)/4
    let closed (x y z w : Fin 4) :=
      ((∑ i, K a i x * K b i y) / 4) * ((∑ j, K c j z * K d j w) / 4)
    let opened (x y z w : Fin 4) :=
      (∑ i, K a i x * K b i y * K c i z * K d i w) / 4
    let gap (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :=
      ∑ x, ∑ y, if x = y then 0 else P x x y y - P x y x y
    gap closed = 3/16 * (a*b*(1-c*d) + c*d*(1-a*b)) + 3/4 * (a*b*c*d) ∧
    gap opened = 3/16 * (a*b*(1-c)*(1-d) + c*d*(1-a)*(1-b) -
      a*c*(1-b)*(1-d) - b*d*(1-a)*(1-c)) ∧
    gap opened = 3/16 * ((a-d)*(b-c)) ∧
    0 < (1-h) * gap closed + h * gap opened :=
  CalibratedInduced.jc_informative_gap a b c d h ha hb hc hd hh hsign
end

section
open CalibratedInduced
theorem quartet_mixture (p w common signal : Quartet → ℝ) (truth : Quartet) (t : ℝ)
    (ht : 0 < t) (hsym : ∀ i j, common i = common j)
    (hmix : ∀ r, p r * w r = common r + t * signal r)
    (hgap : ∀ r, r ≠ truth → signal r < signal truth) :
    ∀ q, q ≠ truth → quartetScore p w truth < quartetScore p w q :=
  CalibratedInduced.quartet_mixture p w common signal truth t ht hsym hmix hgap
end

section
open CalibratedInduced
theorem plurality_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b : Ω → ℕ) (ha : ∀ x, a (swap x) = b x)
    (u v : Ω → ℝ) (hu : ∀ x, u (swap x) = v x) (order : ∀ x, b x ≤ a x → v x ≤ u x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (strict : ∃ x, a x = L ∧ b x = 0 ∧ 0 < weight x ∧ v x < u x) :
    (∑ x, weight x * (p ^ a x * q ^ b x) * v x) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * u x :=
  CalibratedInduced.plurality_gap swap hs weight hw hw' a b ha u v hu order p q hq hp L hL strict
end

section
open CalibratedInduced
theorem blended_mark_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b c : Ω → ℕ) (ha : ∀ x, a (swap x) = b x) (hc : ∀ x, c (swap x) = c x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (mix : ℝ) (hmix : 0 ≤ mix ∧ mix ≤ 1)
    (all_true : ∃ x, a x = L ∧ b x = 0 ∧ c x = 0 ∧ 0 < weight x) :
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (1 - mix + mix * ((top x:ℝ) / L)) / ties x else 0
    (∑ x, weight x * (p ^ a x * q ^ b x) * mark x (b x)) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * mark x (a x) :=
  CalibratedInduced.blended_mark_gap swap hs weight hw hw' a b c ha hc p q hq hp L hL mix hmix all_true
end

section
open CalibratedInduced
theorem plurality_mark_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b c : Ω → ℕ) (ha : ∀ x, a (swap x) = b x) (hc : ∀ x, c (swap x) = c x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (all_true : ∃ x, a x = L ∧ b x = 0 ∧ c x = 0 ∧ 0 < weight x) :
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (top x:ℝ) / L / ties x else 0
    (∑ x, weight x * (p ^ a x * q ^ b x) * mark x (b x)) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * mark x (a x) :=
  CalibratedInduced.plurality_mark_gap swap hs weight hw hw' a b c ha hc p q hq hp L hL all_true
end

section
open CalibratedInduced
theorem multinomial_plurality_gap (L : ℕ) (hL : 0 < L) (p q : ℝ)
    (hq : 0 ≤ q) (hp : q < p) (hsum : p + 2*q ≤ 1) :
    let Ω := Fin (L+1) × Fin (L+1) × Fin (L+1)
    let a (x : Ω) := x.1.val
    let b (x : Ω) := x.2.1.val
    let c (x : Ω) := x.2.2.val
    let total (x : Ω) := a x + b x + c x
    let rest (x : Ω) := L - total x
    let weight (x : Ω) := if total x ≤ L then
      (L.factorial : ℝ) / ((a x).factorial * (b x).factorial * (c x).factorial *
        (rest x).factorial : ℕ) * q ^ c x * (1-p-2*q) ^ rest x else 0
    let prob (x : Ω) := weight x * (p ^ a x * q ^ b x)
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (top x:ℝ) / L / ties x else 0
    (∑ x : Ω, prob x * mark x (b x)) < ∑ x : Ω, prob x * mark x (a x) :=
  CalibratedInduced.multinomial_plurality_gap L hL p q hq hp hsum
end

section
open CalibratedInduced
theorem pooled_coverage :
    (∀ s, (univ.filter fun i => observed s i ∧ trueAttachment i ≤ splitAfter s).card = 2 ∧
      (univ.filter fun i => observed s i ∧ splitAfter s < trueAttachment i).card = 2) ∧
    (∀ p ∈ unorderedPairs, 0 < seenCount p) :=
  CalibratedInduced.pooled_coverage
end

section
open CalibratedInduced
theorem pooled_gap :
    chainScore trueAttachment pooledDistance - chainScore rivalAttachment pooledDistance =
      1 / 4 :=
  CalibratedInduced.pooled_gap
end

section
open CalibratedInduced
theorem pooled_norm :
    (∑ p ∈ unorderedPairs, |chainWeight trueAttachment p - chainWeight rivalAttachment p|) =
      7 / 4 :=
  CalibratedInduced.pooled_norm
end

section
open CalibratedInduced
theorem pooled_robust (D : Fin 6 × Fin 6 → ℝ)
    (error : ∀ p ∈ unorderedPairs, |D p - pooledDistance p| < 1 / 7) :
    chainScore rivalAttachment D < chainScore trueAttachment D :=
  CalibratedInduced.pooled_robust D error
end

section
open CalibratedInduced
theorem pooled_failure {Ω : Type*} [Fintype Ω]
    (P : Fin 6 × Fin 6 → Ω → ℝ) (hP : ∀ p ∈ unorderedPairs, isLaw (P p))
    (reported gene ideal support : Fin 6 × Fin 6 → Ω → ℝ)
    (hunit : ∀ p ∈ unorderedPairs, ∀ i, 0 ≤ reported p i ∧ reported p i ≤ 1)
    (hmark : ∀ p ∈ unorderedPairs, ∀ i, 31/32 ≤ support p i ∧ support p i ≤ 1)
    (hid : ∀ p ∈ unorderedPairs, (∑ i, P p i * ideal p i) = pooledDistance p)
    (hgene : ∀ p ∈ unorderedPairs, (∑ i, P p i * |gene p i - ideal p i|) ≤ 1/12)
    (hcall : ∀ p ∈ unorderedPairs, (∑ i, P p i * |reported p i - gene p i|) ≤ 1/64) :
    let D := fun p => ∑ i, P p i * (support p i * reported p i)
    chainScore rivalAttachment D < chainScore trueAttachment D :=
  CalibratedInduced.pooled_failure P hP reported gene ideal support hunit hmark hid hgene hcall
end

section
open CalibratedInduced
theorem raw_quartet_reversal (η : ℝ) (hη : 0 < η ∧ η < 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      ∀ q : Quartet, q ≠ 1 →
        let w := fun r : Quartet => if r = 1 then 1 else 1 - η
        quartetScore (quartetMass u 0) w 1 < quartetScore (quartetMass u 0) w q :=
  CalibratedInduced.raw_quartet_reversal η hη
end

section
open CalibratedInduced
theorem unknown_selection (truth rival : Quartet) (hne : truth ≠ rival) :
    let trueLaw := quartetMass (3 / 4) truth
    let rivalLaw := quartetMass (3 / 4) rival
    let propensity := fun p : Quartet → ℝ => fun q => 1 / (8 * p q)
    trueLaw truth > trueLaw rival ∧ rivalLaw rival > rivalLaw truth ∧
    (∀ q, 0 < propensity trueLaw q ∧ propensity trueLaw q ≤ 1 ∧
      0 < propensity rivalLaw q ∧ propensity rivalLaw q ≤ 1) ∧
    selectedLaw trueLaw (propensity trueLaw) = selectedLaw rivalLaw (propensity rivalLaw) ∧
    selectedLaw trueLaw (propensity trueLaw) none = 5 / 8 :=
  CalibratedInduced.unknown_selection truth rival hne
end

section
open CalibratedInduced
theorem split_deficit_from_orders {Order : Type*} [Fintype Order] (p : Order → ℝ) (hp : isLaw p)
    (crossings : Order → ℕ) (n : ℕ)
    (hn : ∀ o, 2 ≤ crossings o ∧ crossings o ≤ n) :
    let score := (∑ o, p o * (crossings o : ℝ)) / 2
    1 ≤ score ∧ score ≤ (n : ℝ)/2 ∧
    ((∀ o, crossings o = 2) → score = 1) ∧
    ((∑ o, if 4 ≤ crossings o then p o else 0) ≥ 1/2 → 3/2 ≤ score) :=
  CalibratedInduced.split_deficit_from_orders p hp crossings n hn
end

section
open CalibratedInduced
theorem population_gap {Mask : Type*} [Fintype Mask]
    (reference minLength gap : Mask → ℝ) (changes : Mask → Prop) [DecidablePred changes]
    (href : ∀ s, 0 < reference s) (hmin : ∀ s, 0 < minLength s)
    (hchanged : ∀ s, changes s → minLength s / 2 ≤ gap s)
    (hsame : ∀ s, ¬ changes s → gap s = 0) :
    splitDeficit reference minLength changes ≤ ∑ s, reference s * gap s ∧
    ((∑ s, reference s * gap s) = 0 ↔ ∀ s, ¬ changes s) :=
  CalibratedInduced.population_gap reference minLength gap changes href hmin hchanged hsame
end

end CalibratedInducedChallenge
