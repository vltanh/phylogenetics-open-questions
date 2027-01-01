module

public import CriticalCensus.Monotonicity
public import CriticalCensus.Classification

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

open Filter Topology

/-- **Lemma 1** (`lem:testing`). Positive limiting distance and failure of uniform forgetting. -/
theorem census_solvable_iff {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M) (b : ℕ) :
    (∃ (i j : Fin (q+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ)) ↔ ¬ Forgets b M Set.univ := by
  constructor
  · rintro ⟨i,j,ℓ,hℓ,h⟩ hf
    obtain ⟨N,hN⟩ := hf (ℓ/2) (by positivity)
    have hu : ℓ ≤ ℓ/2 := le_of_tendsto h
      (eventually_atTop.mpr ⟨N, fun n hn => hN n hn i trivial j trivial⟩)
    linarith
  · contrapose!
    intro h ε hε
    have ha : ∀ᶠ n : ℕ in atTop, ∀ i j, distance b M n i j ≤ ε := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      have hlow : BddBelow (Set.range (fun n => distance b M n i j)) := by
        refine ⟨0,?_⟩
        rintro _ ⟨n,rfl⟩
        exact (abs_nonneg _).trans (le_distance hM b n i j
          (f := fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩))
      have ht := tendsto_atTop_ciInf (census_antitone hM b i j) hlow
      apply Filter.Eventually.mono ((tendsto_order.mp ht).2 ε ?_)
      · exact fun _ hlt => hlt.le
      · refine lt_of_le_of_lt ?_ hε
        exact le_of_not_gt (fun hl => h i j _ hl ht)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    exact ⟨N,fun n hn i _ j _ => hN n hn i j⟩

/-- **Main theorem** (`thm:main`). Census nonreconstruction for every finite irreducible channel at and below the threshold. -/
theorem census_nonreconstruction {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    ¬ ∃ (i j : Fin (d+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ) := by
  rw [census_solvable_iff hM,not_not]
  exact (irreducible_census hd hb hM hi hs).1

end CriticalCensus
