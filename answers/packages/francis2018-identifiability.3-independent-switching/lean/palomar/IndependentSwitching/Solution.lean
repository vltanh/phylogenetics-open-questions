import IndependentSwitching.Main

/-! Proof-bearing counterpart of the independent Challenge. -/

noncomputable section
open scoped BigOperators
open Matrix Kronecker
open IndependentSwitching
namespace IndependentSwitchingChallenge
variable {S T F A : Type*} [Fintype S] [Fintype T] [Fintype F]
  [DecidableEq S] [DecidableEq T]

theorem hmm_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  exact IndependentSwitching.hmm_identifiable M N hPM hPN hEM hEN hLaw

theorem state_count_identifiable [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    Fintype.card S = Fintype.card T := by
  exact IndependentSwitching.state_count_identifiable M N hPM hPN hEM hEN hLaw

theorem finite_word_witness [Fintype A] [Nonempty S] [Nonempty T]
    (M : Model S A) (N : Model T A)
    (hPM : Nonsingular M) (hPN : Nonsingular N)
    (hEM : Separated M) (hEN : Separated N)
    (hne : ¬ ∃ e : S ≃ T,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, M.transition i j = N.transition (e i) (e j))) :
    ∃ w, wordProbability M w ≠ wordProbability N w := by
  exact IndependentSwitching.finite_word_witness M N hPM hPN hEM hEN hne

theorem inverseSwitchingKernel_mul (ps : List ℝ) (hp : NoFairRates ps) :
    inverseSwitchingKernel ps * switchingKernel ps = 1 := by
  exact IndependentSwitching.inverseSwitchingKernel_mul ps hp

theorem switchingKernel_injective_iff (ps : List ℝ) :
    Function.Injective (switchingKernel ps).mulVec ↔ NoFairRates ps := by
  exact IndependentSwitching.switchingKernel_injective_iff ps

theorem independent_switching_identifiable {A : Type*} [Fintype A]
    (ps qs : List ℝ)
    (M : Model (Bits ps.length) A) (N : Model (Bits qs.length) A)
    (hM : M.transition = switchingKernel ps) (hN : N.transition = switchingKernel qs)
    (hp : NoFairRates ps) (hq : NoFairRates qs)
    (hEM : Separated M) (hEN : Separated N) (hLaw : SameWordLaw M N) :
    ps.length = qs.length ∧ ∃ e : Bits ps.length ≃ Bits qs.length,
      (∀ i a, M.emission i a = N.emission (e i) a) ∧
      (∀ i j, switchingKernel ps i j = switchingKernel qs (e i) (e j)) := by
  exact IndependentSwitching.independent_switching_identifiable ps qs M N hM hN hp hq hEM hEN hLaw

theorem fresh_coordinate_lumping [Fintype A] [Nonempty F]
    (M : Model (S × F) A) (N : Model S A)
    (hP : ∀ s f t g, M.transition (s,f) (t,g) =
      N.transition s t * uniformWeight F)
    (hE : ∀ s a, N.emission s a = uniformWeight F * ∑ f, M.emission (s,f) a) :
    SameWordLaw M N := by
  exact IndependentSwitching.fresh_coordinate_lumping M N hP hE

theorem binary_fair_fibre (a b c d : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    SameWordLaw (binaryModel (1/2) a b (by norm_num) ha hb)
      (binaryModel (1/2) c d (by norm_num) hc hd) ↔ a + b = c + d := by
  exact IndependentSwitching.binary_fair_fibre a b c d ha hb hc hd

theorem binary_fibre_interval (s a : ℝ) :
    (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ s-a ∧ s-a ≤ 1) ↔
      max 0 (s-1) ≤ a ∧ a ≤ min 1 s := by
  exact IndependentSwitching.binary_fibre_interval s a

theorem fair_examples_same_word_law : SameWordLaw fairExample₁ fairExample₂ := by
  exact IndependentSwitching.fair_examples_same_word_law

theorem fair_examples_separated : Separated fairExample₁ ∧ Separated fairExample₂ := by
  exact IndependentSwitching.fair_examples_separated

theorem fair_examples_not_emission_isomorphic :
    ¬ ∃ e : Bool ≃ Bool, ∀ i a, fairExample₁.emission i a = fairExample₂.emission (e i) a := by
  exact IndependentSwitching.fair_examples_not_emission_isomorphic

end IndependentSwitchingChallenge
