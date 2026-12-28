module

public import GallCoverage.Rank
public import GallCoverage.Width

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `thm:linear` -/
theorem threshold_linear (t : SimpleTable) (n k : ℕ) (large : 3 ≤ n)
    (code : ∀ r, Bool → t.graph (r+4))
    (admit : ∀ r, r+4 ≤ n → Fintype.card (Chain.Retic r) ≤ k →
      ∀ b, code r b ∈ t.catalogue (r+4))
    (faithful : ∀ r, code r false = code r true → Chain.Same (r:=r) none)
    (project : ∀ r, (∀ x : Chain.Taxon r, Chain.Same (some x)) → ∀ i,
      t.deletion (r+4) (code r false) i = t.deletion (r+4) (code r true) i) :
    min n (3 + k/3) ≤ t.threshold n k ∧
    t.threshold n k ≤ min n (min (max 3 (k+1)) (max 4 k)) := by
  obtain ⟨floor,cap,level,_⟩ := threshold_range t n k large
  refine ⟨?_,le_min cap level⟩
  by_cases low : min n (3 + k/3) ≤ 3
  · exact low.trans floor
  let r := min n (3 + k/3) - 4
  have eq : min n (3 + k/3) = r+4 := by omega
  have budget : Fintype.card (Chain.Retic r) ≤ k := by
    rw [(chain_rank r).2.1]
    omega
  have fits : r+4 ≤ n := by omega
  have hit : t.collision (r+4) :=
    ⟨code r false,admit r fits budget false,code r true,admit r fits budget true,
      fun e => chain_distinct r (faithful r e),project r (chain_deletion r)⟩
  rw [eq]
  exact le_sup (f := id) ((order_mem ..).mpr (.inr ⟨fits,by omega,by omega,by omega,hit⟩))

end GallCoverageProof
