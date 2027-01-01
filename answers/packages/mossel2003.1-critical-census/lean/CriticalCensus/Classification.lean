module

public import CriticalCensus.Restriction
public import CriticalCensus.Separation
public import CriticalCensus.Application
public import CriticalCensus.Transient

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

/-- **Theorem B** (`ext:classification`). Forgetting on all states in terms of a closed irreducible class and its complement. -/
theorem census_classification {q d b : ℕ} {M : Channel q} {e : Fin (d+1) ↪ Fin q}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M (Set.range e))
    (hi : IrreducibleChannel (restricted M e)) :
    Forgets b M Set.univ ↔ Below b (restricted M e) ∧
      spectralBound (transientMatrix b M (Set.range e)) := by
  have hk := restriction_stochastic hM hR
  have hn : (Set.range e).Nonempty := ⟨e 0, 0, rfl⟩
  constructor
  · intro hf
    have hcl : Forgets b M (Set.range e) := fun ε hε => by
      obtain ⟨N,hN⟩ := hf ε hε
      exact ⟨N, fun n h i _ j _ => hN n h i trivial j trivial⟩
    refine ⟨?_,(transient_threshold hb hM hn hR hcl).mp hf⟩
    by_contra hg
    obtain ⟨i,j,ε,hε,hs⟩ := strict_separation hb hk hg
    obtain ⟨N,hN⟩ := hf (ε/2) (by positivity)
    have h := hN N le_rfl (e i) trivial (e j) trivial
    rw [restriction_tv hM hR] at h
    linarith [hs N]
  · rintro ⟨hbound,hs⟩
    have hcl : Forgets b M (Set.range e) := by
      intro ε hε
      by_cases hd : 0 < d
      · obtain ⟨N,hN⟩ :=
          (irreducible_census hd hb hk hi hbound).1 ε hε
        refine ⟨N,?_⟩
        rintro n hn' _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        rw [restriction_tv hM hR]
        exact hN n hn' i trivial j trivial
      · have he : d = 0 := by omega
        subst d
        refine ⟨0,?_⟩
        rintro n _ _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        rw [show i = j from Fin.ext (by omega)]
        apply distance_le
        intro f _
        simpa using hε.le
    exact (transient_threshold hb hM hn hR hcl).mpr hs

end CriticalCensus
