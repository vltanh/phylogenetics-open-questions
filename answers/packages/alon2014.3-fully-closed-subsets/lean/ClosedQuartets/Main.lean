module

public import ClosedQuartets.Semantic

@[expose] public section

namespace ClosedQuartets

/-- No sound inference with at most `k` premises can enlarge the set. -/
theorem bounded_step_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k) (hstep : BoundedStep X k Q R) : R = Q := by
  obtain ⟨S, hSQ, hSk, q, hq, hqX, hinfer, rfl⟩ := hstep
  have hqS := (hclosed S hSQ hSk q hq hqX).mp hinfer
  exact Finset.insert_eq_of_mem (hSQ hqS)

/-- Iterating arbitrary sound rules of bounded premise size also makes no progress. -/
theorem bounded_chain_stagnates {X : Finset ℕ} {Q R : Finset Quartet} {k : ℕ}
    (hclosed : SmallClosed X Q k)
    (hchain : Relation.ReflTransGen (BoundedStep X k) Q R) : R = Q := by
  induction hchain with
  | refl => rfl
  | @tail B C _ hstep ih =>
    subst B
    exact bounded_step_stagnates hclosed hstep

/-- Preserve all finite source parameters and the global score bound while replacing
2-closure with full closure.  ASY supplies `source` in the asymptotic regime in the paper. -/
theorem upgrade_source_witness (background : SlimCompatibilityTheorem)
    {X : Finset ℕ} {m k : ℕ} {b : ℚ}
    (hX : X.Nonempty) (source : SourceWitness X m k b) : ClosedWitness X m k b := by
  obtain ⟨Q, hcard, hQ, hsep, htf, hscore⟩ := source
  exact ⟨Q, hcard, hQ, source_small_closed background hX hQ hsep htf, hscore⟩

end ClosedQuartets
