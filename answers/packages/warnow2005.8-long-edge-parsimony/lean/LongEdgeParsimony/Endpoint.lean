module

public import LongEdgeParsimony.Boundary

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}

theorem components_pos (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) (h : U.Nonempty) :
    0 < Components T U := by
  let _ : Nonempty (↑U : Set V) := ⟨⟨h.choose, h.choose_spec⟩⟩
  unfold Components
  exact Nat.card_pos

theorem sparse_boundary (T : LongEdgeParsimony.BinaryTree V) (U : Finset V)
    (h : (U ∩ Leaves T).card ≤ 1) : U.card ≤ (Boundary T U).card := by
  obtain he | he := U.eq_empty_or_nonempty
  · simp [he]
  have := components_pos T U he
  have := boundary_identity T U
  omega

def touches (E : Finset (Extremity M)) : Finset (Adjacency M) :=
  univ.filter fun f => (E ∩ f).Nonempty

theorem endpoint_cover (g : Genome M) (E : Finset (Extremity M)) :
    E.card ≤ 2 * ((touches E).filter fun f => f ∈ Adj g).card := by
  let A := (touches E).filter fun f => f ∈ Adj g
  have hs : E ⊆ A.biUnion id := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := adjacent_covers g x
    exact mem_biUnion.mpr ⟨f,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ⟨x, mem_inter.mpr ⟨hx,hxf⟩⟩⟩, hf⟩, hxf⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _f ∈ A, 2 := sum_le_sum fun _ h => adjacent_arity g (mem_filter.mp h).2
    _ = _ := by simp [A, mul_comm]

/-- The endpoint-count inequality in Theorem 3. -/
theorem private_endpoint_bound {V : Type*} [DecidableEq V] [Fintype V] {M : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (E : Finset (Extremity M))
    (A : V → Genome M)
    (hPrivate : ∀ f : Adjacency M, (E ∩ f).Nonempty →
      (Support A f ∩ Leaves T).card ≤ 1) :
    Fintype.card V * E.card ≤ 2 *
      ∑ f ∈ (Finset.univ : Finset (Adjacency M)).filter (fun f => (E ∩ f).Nonempty),
        (Boundary T (Support A f)).card := by
  let E' := touches E
  calc
    _ = ∑ _ : V, E.card := by simp
    _ ≤ ∑ v, 2 * ((E'.filter fun f => f ∈ Adj (A v)).card) :=
      sum_le_sum fun v _ => endpoint_cover (A v) E
    _ = 2 * ∑ f ∈ E', (Support A f).card := by
      simp only [Support, card_filter, ← mul_sum]
      rw [sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (sum_le_sum fun f hf =>
      sparse_boundary T _ (hPrivate f (mem_filter.mp hf).2))

end LongEdgeParsimonyProof
