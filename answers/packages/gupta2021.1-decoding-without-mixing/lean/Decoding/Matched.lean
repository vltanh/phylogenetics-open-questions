module
public import Decoding.Blocks
public import Decoding.Columns

@[expose] public noncomputable section
namespace Decoding

private lemma majorityColumn {b : ℕ} (bits : List (Fin b → Bool))
    (pos : 0 < bits.length) (i : Fin b)
    (h : bits.length < 2 * (bits.filter (fun z => z i)).length) :
    1/2 < frequency (bits.map asAlignment) ({(0,i), (1,i)} : Finset (Fin 2 × Fin b)) := by
  let has := fun z : Fin b → Bool =>
    decide (({(0,i), (1,i)} : Finset (Fin 2 × Fin b)) ∈ asAlignment z)
  have sub : (bits.filter (fun z => z i)).length ≤ (bits.filter has).length :=
    (List.monotone_filter_right bits fun z hz =>
      decide_eq_true (Blocks.matched_mem z i hz)).length_le
  have bound : (bits.length : ℝ) < 2 * ((bits.filter has).length : ℝ) := by
    exact_mod_cast h.trans_le (Nat.mul_le_mul_left 2 sub)
  rw [frequency, List.filter_map, List.length_map, List.length_map,
    lt_div_iff₀ (by positivity)]
  change (1/2 : ℝ) * bits.length < (bits.filter has).length
  linarith

theorem matchedPath {b : ℕ} (blocks : 1 ≤ b) (bits : List (Fin b → Bool))
    (h : ∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) :
    let trace := bits.map asAlignment
    let B := asAlignment (fun _ : Fin b => true)
    IsDecoder (blockRows b) trace B ∧
    ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0 := by
  have hit (i : Fin b) : ∃ z ∈ bits, z i = true := by
    have pos : 0 < (bits.filter (fun z => z i)).length := by
      have := h i
      omega
    obtain ⟨z, hz⟩ := List.length_pos_iff_exists_mem.mp pos
    exact ⟨z, List.mem_filter.mp hz⟩
  obtain ⟨z, hz, _⟩ := hit ⟨0, blocks⟩
  have nonempty := List.length_pos_iff_exists_mem.mpr (show ∃ z, z ∈ bits from ⟨z, hz⟩)
  refine majorityDecoder _ _ _ ?_ (Blocks.path bits hit) ?_
  · intro s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
    exact Blocks.valid x
  · rintro ⟨r,i⟩
    have mem := Blocks.matched_mem (fun _ : Fin b => true) i rfl
    have res : (r,i) ∈ ({(0,i), (1,i)} : Finset (Fin 2 × Fin b)) := by
      fin_cases r <;> simp
    rw [atOfMem (Blocks.valid _) mem res]
    exact majorityColumn bits nonempty i (h i)

end Decoding
