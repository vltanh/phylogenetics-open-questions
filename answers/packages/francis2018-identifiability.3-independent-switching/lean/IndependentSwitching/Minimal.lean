module

public import IndependentSwitching.Cutoff

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Matrix Module

variable {S T A : Type*} [Fintype S] [Fintype T] [Fintype A]
  [Nonempty S] [Nonempty T] [DecidableEq S] [DecidableEq T]

theorem observable_dimension (M : Model S A) (N : Model T A) (h : SameWordLaw M N) :
    finrank ℝ (Submodule.span ℝ (Set.range (feature M))) =
    finrank ℝ (Submodule.span ℝ (Set.range (feature N))) := by
  have hg := (sameWordLaw_moments M N h).1
  let f := Finsupp.linearCombination ℝ (feature M)
  let g := Finsupp.linearCombination ℝ (feature N)
  have he : f.ker = g.ker := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hh : uniformWeight S * (f v ⬝ᵥ f v) = uniformWeight T * (g v ⬝ᵥ g v) :=
      bilinear_combinations_eq (feature M) (feature N)
        (gramForm (uniformWeight S)) (gramForm (uniformWeight T)) hg v v
    rw [← dotProduct_self_eq_zero, ← dotProduct_self_eq_zero (v := g v)]
    exact ⟨fun hf => (mul_eq_zero.mp (hh.symm.trans (by rw [hf,mul_zero]))).resolve_left
      uniformWeight_pos.ne',
      fun hg' => (mul_eq_zero.mp (hh.trans (by rw [hg',mul_zero]))).resolve_left
        uniformWeight_pos.ne'⟩
  have hfg := LinearEquiv.finrank_eq
    ((f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ he)).trans g.quotKerEquivRange)
  rw [← Finsupp.range_linearCombination, ← Finsupp.range_linearCombination]
  exact hfg

/-- `thm:minimal` Such a model realizes the smallest possible order among symmetric representations. -/
theorem minimal_order (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (he : Separated M) (h : SameWordLaw M N) :
    Fintype.card S ≤ Fintype.card T := by
  have hd := observable_dimension M N h
  rw [feature_span_top M hM he, finrank_top, finrank_pi] at hd
  rw [hd, ← finrank_pi ℝ]
  exact Submodule.finrank_le _

theorem equal_order (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (he : Separated M) (h : SameWordLaw M N)
    (hsize : Fintype.card T ≤ Fintype.card S) : Nonsingular N ∧ Separated N := by
  have hc := (minimal_order M N hM he h).antisymm hsize
  have hf := feature_span_top M hM he
  have hd := observable_dimension M N h
  rw [hf, finrank_top, finrank_pi, hc, ← finrank_pi ℝ] at hd
  have hg := Submodule.eq_top_of_finrank_eq hd.symm
  constructor
  · change Function.Injective N.transition.mulVecLin
    rw [LinearMap.injective_iff_surjective, ← LinearMap.range_eq_top]
    apply top_unique
    rw [← hg, Submodule.span_le]
    rintro _ ⟨w,rfl⟩
    exact ⟨wordVector N w, rfl⟩
  · obtain ⟨hG,hD,_⟩ := sameWordLaw_moments M N h
    choose f hF using frame_emission_inclusion (feature M) (feature N) M.emission N.emission
      (uniformWeight S) (uniformWeight T) uniformWeight_pos uniformWeight_pos hf hg hG hD
    have hinj : Function.Injective f := by
      intro i j hij
      exact he ((hF i).trans ((congrArg N.emission hij).trans (hF j).symm))
    have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hc⟩).2
    intro i j hij
    obtain ⟨a, rfl⟩ := hsurj i
    obtain ⟨b, rfl⟩ := hsurj j
    exact congrArg f (he ((hF a).trans (hij.trans (hF b).symm)))

/-- `thm:minimal` Every competitor of at most that order is identified by a finite block. -/
theorem bounded_competitor (M : Model S A) (N : Model T A)
    (hM : Nonsingular M) (he : Separated M) (n : ℕ)
    (hsize : Fintype.card T ≤ Fintype.card S) (hbound : 2 * Fintype.card S ≤ n + 1) :
    (∀ w : List A, w.length = n → wordProbability M w = wordProbability N w) ↔
      ∃ e : S ≃ T, (∀ i a, M.emission i a = N.emission (e i) a) ∧
        (∀ i j, M.transition i j = N.transition (e i) (e j)) := by
  rw [← block_law M N n (by omega)]
  constructor
  · intro h
    obtain ⟨hn,hf⟩ := equal_order M N hM he h hsize
    exact hmm_identifiable M N hM hn he hf h
  · rintro ⟨e,hE,hP⟩
    exact law_transport _ _ e hE hP

end IndependentSwitching
