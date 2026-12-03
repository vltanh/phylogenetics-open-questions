import Mathlib

set_option autoImplicit false

namespace ViterbiGumbelChallenge

open scoped BigOperators

def hitMode (q : ℝ) : Prop := q = 0 ∨ q = 1 / 2

noncomputable def nullLoop (L : ℕ) : ℝ := (L : ℝ) / (L + 1)

noncomputable def flankLoop (L : ℕ) (q : ℝ) : ℝ := (L : ℝ) / (L + 2 + q / (1 - q))

noncomputable def flankShift (L : ℕ) (q : ℝ) : ℝ := -Real.log (flankLoop L q)

noncomputable def layoutFactor (L : ℕ) (q : ℝ) : ℝ :=
  (1 - q) * (1 - flankLoop L q)^2 * (flankLoop L q)^L /
    ((1 - nullLoop L) * (nullLoop L)^L)

noncomputable def repeatFactor (L : ℕ) (q : ℝ) : ℝ := q * (1 - flankLoop L q)

abbrev Interval (L : ℕ) := Fin L × Fin L

def intervalLength {L : ℕ} (I : Interval L) : ℕ := I.2.val + 1 - I.1.val

def intervalPositions {L : ℕ} (I : Interval L) : Finset (Fin L) :=
  Finset.Icc I.1 I.2

def intervals (L : ℕ) : Finset (Interval L) :=
  Finset.univ.filter fun I => I.1 ≤ I.2

noncomputable def layouts (L : ℕ) : Finset (Finset (Interval L)) := by
  classical
  exact Finset.univ.filter fun F =>
    F.Nonempty ∧ (∀ I ∈ F, I.1 ≤ I.2) ∧
      (∀ I ∈ F, ∀ J ∈ F, I ≠ J → I.2 < J.1 ∨ J.2 < I.1)

noncomputable def finiteMax {A : Type} (items : Finset A) (value : A → ℝ) : ℝ := by
  classical
  exact if hi : items.Nonempty then items.sup' hi value else 0

noncomputable def oneDomainMax {L : ℕ} (q : ℝ) (W : Interval L → ℝ) : ℝ :=
  finiteMax (intervals L) fun I => W I / (flankLoop L q) ^ intervalLength I

noncomputable def viterbiOdds {L : ℕ} (q : ℝ) (W : Interval L → ℝ) : ℝ :=
  layoutFactor L q * finiteMax (layouts L) (fun F =>
    (repeatFactor L q)^(F.card - 1) *
      ∏ I ∈ F, W I / (flankLoop L q) ^ intervalLength I)

noncomputable def productProbability {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (event : (Fin L → A) → Prop) : ℝ := by
  classical
  exact ∑ x : Fin L → A, if event x then (∏ i : Fin L, r (x i)) else 0

def nonlattice {A : Type} (r Y : A → ℝ) : Prop :=
  ∀ (offset span : ℝ), 0 < span →
    ∃ a, 0 < r a ∧ ∀ k : ℤ, Y a ≠ offset + (k : ℝ) * span

noncomputable def segmentMax {A : Type} {L : ℕ}
    (Y : A → ℝ) (d : ℝ) (least most : ℕ) (x : Fin L → A) : ℝ :=
  max 0 (finiteMax ((intervals L).filter fun I =>
    least ≤ intervalLength I ∧ intervalLength I ≤ most)
    (fun I => ∑ i ∈ intervalPositions I, Y (x i) + d))

noncomputable def gumbelCDF (α K x : ℝ) : ℝ := Real.exp (-K * Real.exp (-α * x))

noncomputable def fragmentWeight (N : ℕ) : ℝ := 2 / ((N : ℝ) * (N + 1))

noncomputable def nullLetter (a : Fin 3) : ℝ := if a.val < 2 then 1 / 4 else 1 / 2

noncomputable def baseMultiplier (a : Fin 3) : ℝ :=
  if a.val = 0 then 7 / 5 else if a.val = 1 then 1 / 5 else 1

noncomputable def multiplier (α : ℝ) (a : Fin 3) : ℝ :=
  Real.rpow (baseMultiplier a) (2 / α)

noncomputable def rho (α : ℝ) : ℝ := ∑ a : Fin 3, nullLetter a * multiplier α a

noncomputable def biasedOdds (α : ℝ) (a : Fin 3) : ℝ := multiplier α a / rho α

noncomputable def insertionFactor (α : ℝ) : ℝ := (1 - rho α) / (2 * (rho α)^3)

noncomputable def insertionMass (α : ℝ) {N : ℕ} (J : Interval N) (k : ℕ) : ℝ :=
  if J.1.val = 0 ∧ 1 ≤ J.2.val then
    match k with
    | 0 => 1 / 2
    | t + 1 => ((1 - rho α) / 2) * (rho α)^t
  else
    if k = 0 then 1 else 0

noncomputable def padOdds (a : Fin 3) : ℝ :=
  if a.val = 0 then 3 / 2 else if a.val = 1 then 1 / 2 else 1

def optionalInsertions {N : ℕ} (informative : Bool) (J : Interval N) : Finset (Fin N) :=
  if informative then
    (intervalPositions J).filter fun i => J.1 < i ∧ 2 ≤ i.val
  else ∅

def wordAt {L : ℕ} (x : Fin L → Fin 3) (pos : ℕ) : Fin 3 :=
  if h : pos < L then x ⟨pos, h⟩ else 0

noncomputable def paddedViterbiDomain {L : ℕ} (α : ℝ) (informative : Bool) (N : ℕ)
    (x : Fin L → Fin 3) (I : Interval L) : ℝ :=
  fragmentWeight N * finiteMax (intervals N) (fun J =>
    let optional := optionalInsertions informative J
    finiteMax ((Finset.range (intervalLength I + 1)).product optional.powerset) (fun config =>
      let k := config.1
      let inserted := config.2
      if intervalLength J + k + inserted.card = intervalLength I then
        (1 / 2 : ℝ)^optional.card * insertionMass α J k *
          (∏ a ∈ Finset.range k, biasedOdds α (wordAt x (I.1.val + 1 + a))) *
          ∏ i ∈ intervalPositions J,
            let shift := (if 1 ≤ i.val then k else 0) +
              (inserted.filter fun j => j ≤ i).card
            let a := wordAt x (I.1.val + (i.val - J.1.val) + shift)
            if i.val < 2 then biasedOdds α a else if informative then padOdds a else 1
      else 0))

noncomputable def rareWeight (α : ℝ) : ℝ :=
  let b := multiplier α (1 : Fin 3)
  b / (2 * (1 + b))

noncomputable def homogeneousNull (α : ℝ) (a : Fin 3) : ℝ :=
  if a.val < 2 then rareWeight α / 2 else 1 - rareWeight α

noncomputable def homogeneousLoop (α : ℝ) : ℝ :=
  ∑ a : Fin 3, homogeneousNull α a * multiplier α a

noncomputable def backgroundInsertDomain {L : ℕ} (α : ℝ) (N : ℕ)
    (x : Fin L → Fin 3) (I : Interval L) : ℝ := by
  classical
  let interior := (intervalPositions I).filter fun i => I.1 < i ∧ i < I.2
  let ρ := homogeneousLoop α
  exact fragmentWeight N * finiteMax interior.powerset (fun inserted =>
    let k := inserted.card
    let m := intervalLength I - k
    if m ≤ N ∧ k ≤ m - 1 ∧ (∀ i ∈ inserted, ∀ j ∈ inserted, i.val + 1 ≠ j.val) then
      ρ ^ (m - 1 - k) * (1 - ρ)^k *
        ∏ i ∈ intervalPositions I, if i ∈ inserted then 1 else multiplier α (x i) / ρ
    else 0)

noncomputable def ungappedViterbiDomain {A : Type} {L : ℕ}
    (r Q : A → ℝ) (N : ℕ) (x : Fin L → A) (I : Interval L) : ℝ :=
  if intervalLength I ≤ N then
    fragmentWeight N * ∏ i ∈ intervalPositions I, Q (x i) / r (x i)
  else 0


open scoped BigOperators
open Filter

theorem one_domain_reduction {L : ℕ} (hL : 0 < L)
    (q : ℝ) (hq : hitMode q) (W : Interval L → ℝ)
    (hW : ∀ I, 0 ≤ W I) (hsmall : repeatFactor L q * oneDomainMax q W ≤ 1) :
    viterbiOdds q W = layoutFactor L q * oneDomainMax q W := by
  sorry

theorem segment_max_limit {A : Type} [Fintype A] (r Y : A → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hrs : ∑ a : A, r a = 1)
    (hn : nonlattice r Y) (hm : ∑ a : A, r a * Y a < 0)
    (α : ℝ) (hα : 0 < α) (ht : ∑ a : A, r a * Real.exp (α * Y a) = 1)
    (least : ℕ) (hleast : 0 < least) (most : ℕ → ℕ)
    (hmost : Tendsto (fun L => (most L : ℝ) / Real.log (L : ℝ)) atTop atTop)
    (d : ℕ → ℝ) (hd : ∃ C : ℝ, ∀ᶠ L in atTop, |d L| ≤ C / (L : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) r (fun word =>
        segmentMax Y (d L) least (most L) word ≤ Real.log (L : ℝ) / α + x))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem multiplier_properties (α : ℝ) (hα : 1 < α) :
    0 < rho α ∧ rho α < 1 ∧
      nonlattice nullLetter (fun a => Real.log (multiplier α a)) ∧
      (∑ a : Fin 3, nullLetter a * Real.rpow (multiplier α a) α) = 1 := by
  sorry

theorem nonunit_viterbi_gumbel (α : ℝ) (hα : 1 < α) (q : ℝ) (hq : hitMode q)
    (informative : Bool) (N : ℕ → ℕ) (hN : ∀ᶠ L in atTop, 2 ≤ N L)
    (hsmall : informative = true ∨
      Tendsto (fun L => (N L : ℝ) / (L : ℝ)) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) nullLetter (fun word =>
        viterbiOdds q (paddedViterbiDomain α informative (N L) word) ≤
          layoutFactor L q * fragmentWeight (N L) * insertionFactor α *
            Real.exp (Real.log (L : ℝ) / α + x)))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem background_insert_gumbel (α : ℝ) (hα : 1 < α) (q : ℝ) (hq : hitMode q)
    (N : ℕ → ℕ) (hN : Tendsto (fun L => (N L : ℝ) / Real.log (L : ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) (homogeneousNull α) (fun word =>
        viterbiOdds q (backgroundInsertDomain α (N L) word) ≤
          (layoutFactor L q * fragmentWeight (N L) / homogeneousLoop α) *
            Real.exp (Real.log (L : ℝ) / α + x)))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem ungapped_viterbi_gumbel {A : Type} [Fintype A]
    (r Q : A → ℝ) (hr : ∀ a, 0 < r a) (hQ : ∀ a, 0 < Q a)
    (hrs : ∑ a : A, r a = 1) (hQs : ∑ a : A, Q a = 1) (hne : Q ≠ r)
    (hn : nonlattice r (fun a => Real.log (Q a / r a)))
    (q : ℝ) (hq : hitMode q) (N : ℕ → ℕ)
    (hN : Tendsto (fun L => (N L : ℝ) / Real.log (L : ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) r (fun word =>
        viterbiOdds q (ungappedViterbiDomain r Q (N L) word) ≤
          layoutFactor L q * fragmentWeight (N L) * Real.exp (Real.log (L : ℝ) + x)))
        atTop (𝓝 (gumbelCDF 1 K x)) := by
  sorry

end ViterbiGumbelChallenge
