import QuartetOracle.Bridge
import QuartetOracle.Suppression

namespace QuartetOracle

theorem reduction_correct {Q R : Query} (h : Reduction Q R) : Q.valid ↔ R.valid := by
  cases h with
  | suppress E p q a b c d => exact quartet_suppress E p q a b c d
  | prune E F p q a b c d => exact quartet_prune_bridge E F p q a b c d
  | move E F p q a b c d hF => exact quartet_move_bridge E F p q hF a b c d
  | rename Q R e hE ha hb hc hd =>
      have h := quartet_rename Q.E R.E e hE Q.a Q.b Q.c Q.d
      simpa only [Query.valid, ha, hb, hc, hd] using h
  | flipFirst Q hE => exact quartet_flip_first hE Q.a Q.b Q.c Q.d
  | flipSecond Q hE => exact quartet_flip_second hE Q.a Q.b Q.c Q.d
  | swapPairs Q => exact quartet_swap_pairs Q.E Q.a Q.b Q.c Q.d

theorem trace_correct {Q R : Query} (h : Trace Q R) : Q.valid ↔ R.valid := by
  induction h with
  | refl Q => rfl
  | tail _ hstep ih => exact ih.trans (reduction_correct hstep)

theorem exhaustive_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) : Exhaustive E a b c d ↔ Quartet E a b c d := by
  classical
  constructor
  · rintro ⟨S, _, h, h'⟩
    exact ⟨fun x => x ∈ S, h, h'⟩
  · rintro ⟨P, h, h'⟩
    let S := (Finset.univ : Finset V).filter P
    refine ⟨S, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · exact h.mono (by intro x hx; simp [S, hx])
    · exact h'.mono (by intro x hx; simp [S, hx])

theorem certified_kernel {Q : Query} {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) (h : Trace Q (query E a b c d)) :
    Q.valid ↔ Exhaustive E a b c d :=
  (trace_correct h).trans (exhaustive_iff E a b c d).symm

/-- The degree-3 count of a blob is twice its cycle rank minus two, written
without subtraction so the identity is exact at every allowed natural number. -/
theorem blob_branch_count (C : BlobCounts) : C.degreeThree + 2 = 2 * C.rank := by
  have hv := C.vertexCount
  have hh := C.handshaking
  have he := C.euler
  omega

theorem four_port_kernel_bound (C : BlobCounts) (k marks kernel : ℕ)
    (hk : C.rank ≤ k) (hm : marks ≤ 4) (hker : kernel ≤ C.degreeThree + marks) :
    kernel ≤ 2 * k + 2 := by
  have hc := blob_branch_count C
  omega

theorem cycle_four_port_bound (kernel : ℕ) (hker : kernel ≤ 4) : kernel ≤ 2 * 1 + 2 := by
  omega

/-- The number of four-side assignments times a total order on four marks.
This is an upper bound: noncanonical order entries can simply be left unused. -/
theorem signature_count (s : ℕ) :
    Fintype.card ((Fin 4 → Fin s) × Equiv.Perm (Fin 4)) = 24 * s ^ 4 := by
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Nat.factorial, Nat.mul_comm]

end QuartetOracle
