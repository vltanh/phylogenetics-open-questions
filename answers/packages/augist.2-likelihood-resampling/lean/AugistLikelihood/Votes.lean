module

public import AugistLikelihood.Coupling

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

def code : Bool × Bool × Bool ≃ Sample where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun g := (g 0,g 1,g 2)
  left_inv _ := rfl
  right_inv g := by funext i; fin_cases i <;> rfl

private lemma code_apply (a b c : Bool) : code (a,b,c) = ![a,b,c] := rfl

lemma codeSum {M : Type*} [AddCommMonoid M] (f : Sample → M) :
    (∑ g, f g) = ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
  rw [← code.sum_comp f, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

lemma codeCount (a b c : Bool) : countA ![a,b,c] =
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

/-- `thm:vote` The shared positive internal length makes the triplet choice a strict majority vote. -/
theorem majorityVote (x : ℝ) (hx : 0 < x) (hx' : x < 1) (g : Sample) :
    (2 ≤ countA g ↔ voteScore x g false < voteScore x g true) ∧
    (countA g < 2 ↔ voteScore x g true < voteScore x g false) := by
  let a := 1 - 2*x/3
  let b := x/3
  have hb : 0 < b := by unfold b; linarith
  have hab : b < a := by unfold a b; linarith
  have ha : 0 < a := hb.trans hab
  have h₃ : b*b*b < a*a*a := by gcongr
  have h₂ : b*b*a < a*a*b := by
    nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr hab)]
  obtain ⟨⟨p,q,r⟩,rfl⟩ := code.surjective g
  change (_ ≤ countA ![p,q,r] ↔ voteScore x ![p,q,r] false < voteScore x ![p,q,r] true) ∧
    (countA ![p,q,r] < _ ↔ voteScore x ![p,q,r] true < voteScore x ![p,q,r] false)
  cases p <;> cases q <;> cases r <;>
    norm_num [voteScore, Fin.prod_univ_three, codeCount] <;>
    unfold a b at h₂ h₃ <;> constructor <;> linarith

/-- `prop:coupled` Two explicit laws have identical marginals and different winner probabilities. -/
theorem coupledMarginals :
    (∀ i : Fin 3,
      (∑ g : Fin 3 → Bool, if g i then alignedLaw g else 0) = 2/5 ∧
      (∑ g : Fin 3 → Bool, if g i then dispersedLaw g else 0) = 2/5) ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then alignedLaw g else 0) = 2/5 ∧
    (∑ g : Fin 3 → Bool, if 2 ≤ countA g then dispersedLaw g else 0) = 3/5 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [codeSum, Fintype.sum_bool, alignedLaw, dispersedLaw, codeCount]
  norm_num [codeSum, Fintype.sum_bool, alignedLaw, dispersedLaw, codeCount]

/-- `prop:independent` Independent loci give the cubic majority probability. -/
theorem independentMajority (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    admissible marginal (fun _ => p) (independentVotes p) ∧
    (∑ g, independentVotes p g * majority g) = 3*p^2 - 2*p^3 := by
  refine ⟨⟨fun g => prod_nonneg fun i _ => ?_, ?_, ?_⟩, ?_⟩
  · split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  · simp [codeSum, independentVotes, Fin.prod_univ_three]
    ring
  · intro i
    fin_cases i <;> simp [codeSum, independentVotes, Fin.prod_univ_three, marginal] <;> ring
  · norm_num [codeSum, Fintype.sum_bool, independentVotes, Fin.prod_univ_three, majority, codeCount]
    ring

/-- `lem:layersharp` A joint law realizing any permitted winner frequency. -/
theorem layerWitness (p w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hs : 3*p-2*w ∈ Set.Icc (0:ℝ) 1) :
    admissible marginal (fun _ => p) (layerLaw p w) ∧
    (∑ g, layerLaw p w g * majority g) = w := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g
    have h₀ := hw.1
    have h₁ := sub_nonneg.mpr hw.2
    have h₂ := hs.1
    have h₃ := sub_nonneg.mpr hs.2
    unfold layerLaw
    dsimp
    split_ifs <;> positivity
  · norm_num [codeSum, Fintype.sum_bool, layerLaw, codeCount]
    ring
  · intro i
    fin_cases i <;> norm_num [codeSum, Fintype.sum_bool, layerLaw, codeCount, marginal] <;> ring
  · norm_num [codeSum, Fintype.sum_bool, layerLaw, majority, codeCount]
    ring

/-- `thm:sharp` The full attainable interval for equally distributed triplet votes. -/
theorem sharpMajority (p w : ℝ) :
    (∃ law, admissible marginal (fun _ => p) law ∧
      (∑ g, law g * majority g) = w) ↔
    max 0 ((3*p-1)/2) ≤ w ∧ w ≤ min 1 (3*p/2) := by
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨law,hl,rfl⟩
    have lower := dualBounds _ _ _ majority hl (-(1/2)) 0 (fun _ => 1/2) (fun _ => 1/2)
      (by
        intro g
        obtain ⟨⟨a,b,c⟩,rfl⟩ := code.surjective g
        cases a <;> cases b <;> cases c <;>
          norm_num [envelope, Fin.sum_univ_three, marginal, majority, code_apply, codeCount])
      (by
        intro g
        obtain ⟨⟨a,b,c⟩,rfl⟩ := code.surjective g
        cases a <;> cases b <;> cases c <;>
          norm_num [envelope, Fin.sum_univ_three, marginal, majority, code_apply, codeCount])
    have upper := dualBounds _ _ _ majority hl 0 1 (fun _ => 0) (fun _ => 0)
      (fun g => by simp [envelope,majority]; split <;> norm_num)
      (fun g => by simp [envelope,majority]; split <;> norm_num)
    simp [Set.mem_Icc, expectedEnvelope] at lower upper
    constructor <;> constructor <;> linarith
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨layerLaw p w,layerWitness p w ⟨h₁,h₃⟩ ⟨by linarith,by linarith⟩⟩

end AugistLikelihood
