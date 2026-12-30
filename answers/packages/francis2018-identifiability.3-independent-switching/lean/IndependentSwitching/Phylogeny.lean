module

public import IndependentSwitching.Profiles
public import IndependentSwitching.Quotient
public import IndependentSwitching.Landmarks

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X A H : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype H] {S : Set X} {w : List (Peel X)} {a : A} {μ : ℝ}
    {M : Model H (X → A)} {e : H ≃ Bits (hybridCount w)}

theorem emission_value (hk : 1 < Fintype.card A) (he : pathEmissions S w a μ M e)
    (s : H) (i : ActivePair S) :
    contrast a i.val.1 i.val.2 (M.emission s) =
      (1 - Fintype.card A * μ) ^ lengthProfile S w i (e s) := by
  have hk' : (1 : ℝ) < Fintype.card A := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < Fintype.card A := one_pos.trans hk'
  unfold contrast
  rw [he, div_eq_iff (sub_pos.mpr hk').ne']
  have h := path_channel_contrast μ a a (lengthProfile S w i (e s))
  simp only [indicator, ite_true, mul_one] at h
  rw [← h]
  field_simp

theorem emission_separation (hk : 1 < Fintype.card A) (hm : 0 < μ)
    (hm' : 0 < 1 - Fintype.card A * μ) (hs : pairSeparated S w)
    (he : pathEmissions S w a μ M e) : Separated M := by
  have hk0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h1 := sub_lt_self (1:ℝ) (mul_pos hk0 hm)
  intro s t h
  by_contra hne
  obtain ⟨i,hi⟩ := hs _ _ (e.injective.ne hne)
  apply hi
  apply (pow_right_strictAnti₀ hm' h1).injective
  dsimp only
  rw [← emission_value hk he, ← emission_value hk he, h]

theorem emission_distribution (hk : 1 < Fintype.card A) (he : pathEmissions S w a μ M e)
    (i : ActivePair S) (f : ℝ → ℝ) :
    resolutionMean w (fun d => f ((1 - Fintype.card A * μ)^d i.val.1 i.val.2)) =
      uniformWeight H * ∑ s, f (contrast a i.val.1 i.val.2 (M.emission s)) := by
  rw [profile_moment, uniformWeight, uniformWeight, Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun s => congrArg f (emission_value hk he s i))).symm

theorem history_transport {J : Type*} [Fintype J] (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (a : A) (hk : 1 < Fintype.card A) (μ ν : ℝ)
    (hm : 0 < μ) (hm' : 0 < 1 - Fintype.card A * μ)
    (hn : 0 < ν) (hn' : 0 < 1 - Fintype.card A * ν)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ [])
    (M : Model H (X → A)) (N : Model J (X → A))
    (e : H ≃ Bits (hybridCount w)) (f : J ≃ Bits (hybridCount v))
    (hM : pathEmissions S w a μ M e) (hN : pathEmissions S v a ν N f)
    (g : H ≃ J) (hg : ∀ i r, M.emission i r = N.emission (g i) r) :
    μ = ν ∧ w = v := by
  have h0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Nat.zero_lt_of_lt hk
  suffices heq : 1 - Fintype.card A * μ = 1 - Fintype.card A * ν ∧ w = v from
    ⟨mul_left_cancel₀ h0.ne' (sub_right_injective heq.1), heq.2⟩
  apply unknown_fidelity pick S w v _ _ ow ov hw hv hm' (sub_lt_self _ (mul_pos h0 hm)) hn'
    (sub_lt_self _ (mul_pos h0 hn))
  intro x hx y hy hxy l
  let i : ActivePair S := ⟨(x,y),hx,hy,hxy⟩
  refine (emission_distribution hk hM i l).trans (Eq.trans ?_
    (emission_distribution hk hN i l).symm)
  rw [uniformWeight, uniformWeight, Fintype.card_congr g]
  congr 1
  exact Fintype.sum_equiv g _ _ (fun s => by rw [funext (hg s)])

end IndependentSwitching
