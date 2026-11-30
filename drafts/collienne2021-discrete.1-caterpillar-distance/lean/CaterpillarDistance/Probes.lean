import TimeTreeLimit.UnitGrid

/-! The explicit-input obstruction to the catalogue's sublinear transcription.
The transcript lemma applies to deterministic exact input-probe algorithms. -/
namespace CaterpillarDistance

noncomputable section

def baselineClock (N : ℕ) : TimeTreeLimit.IClock N :=
  fun i => 3*((i.val : ℤ)+1)

def raisedClock {N : ℕ} (j : Fin N) : TimeTreeLimit.IClock N :=
  Function.update (baselineClock N) j (baselineClock N j+1)

theorem baseline_valid (N : ℕ) : TimeTreeLimit.IValid (baselineClock N) := by
  constructor
  · intro i
    dsimp [baselineClock]
    omega
  · intro i j hij
    have hv : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    dsimp [baselineClock]
    omega

theorem raised_valid {N : ℕ} (k : Fin N) : TimeTreeLimit.IValid (raisedClock k) := by
  classical
  constructor
  · intro i
    by_cases hi : i=k
    · subst i
      simp only [raisedClock,Function.update_same,baselineClock]
      omega
    · simp only [raisedClock,Function.update_of_ne hi,baselineClock]
      omega
  · intro i j hij
    have hv : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    by_cases hi : i=k
    · subst i
      by_cases hj : j=k
      · subst j
        simp
      · have hvne : k.val ≠ j.val := fun he => hj (Fin.ext he.symm)
        have hvne' : (k.val : ℤ) ≠ j.val := by exact_mod_cast hvne
        have hvlt : (k.val : ℤ) < j.val := by omega
        simp only [raisedClock,Function.update_same,Function.update_of_ne hj,baselineClock]
        omega
    · by_cases hj : j=k
      · subst j
        simp only [raisedClock,Function.update_same,Function.update_of_ne hi,baselineClock]
        omega
      · simp only [raisedClock,Function.update_of_ne hi,Function.update_of_ne hj,baselineClock]
        omega

theorem raised_clock_unit {N : ℕ} (j : Fin N) :
    TimeTreeLimit.il1 (baselineClock N) (raisedClock j) = 1 := by
  apply TimeTreeLimit.unit_clock_step_l1
  exact ⟨j,Or.inr rfl⟩

theorem raised_differs {N : ℕ} (j : Fin N) : raisedClock j ≠ baselineClock N := by
  intro heq
  have h := congrFun heq j
  simp only [raisedClock,Function.update_same] at h
  omega

/-- If all inputs agreeing on a transcript's queried coordinates receive its
baseline answer, exact answers on one-coordinate perturbations force every
coordinate into that transcript. This is an information lemma, not a runtime
claim about Python. -/
theorem all_clocks_necessary {N : ℕ} (queried : Finset (Fin N))
    (answer : TimeTreeLimit.IClock N → ℤ)
    (same_transcript : ∀ q, (∀ i ∈ queried, q i=baselineClock N i) →
      answer q=answer (baselineClock N))
    (correct_zero : answer (baselineClock N)=0)
    (correct_unit : ∀ j, answer (raisedClock j)=1) : queried=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  by_contra hj
  have agree : ∀ i ∈ queried, raisedClock j i=baselineClock N i := by
    intro i hi
    have hij : i ≠ j := by intro he; subst i; exact hj hi
    exact Function.update_of_ne hij _ _
  have equality := same_transcript (raisedClock j) agree
  rw [correct_unit j,correct_zero] at equality
  omega

end

end CaterpillarDistance
