module
public import Decoding.Columns

@[expose] public noncomputable section

namespace Decoding

variable {X : Type} [DecidableEq X] {n : ℕ} {rows : Rows X n}
  {A B : Alignment X} {samples : List (Alignment X)}

variable [Fintype X]

theorem mismatchSymm (A B : Alignment X) : mismatch A B = mismatch B A := by
  simp only [mismatch, ne_comm]

/-- The incidence bound can use the actual column widths on the side
whose homologies are being counted. -/
theorem pairIncidences {X : Type} [DecidableEq X] [Fintype X] {n : ℕ} {rows : Rows X n}
    (A : Alignment X) {B : Alignment X} (hb : WellFormed rows B) :
    missingPairs A B ≤
      (↑(∑ x ∈ Finset.univ.filter (fun x => columnAt A x ≠ columnAt B x),
        ((columnAt B x).card - 1)) : ℝ) / 2 ∧
    missingPairs A B ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 := by
  let D := Finset.univ.filter fun x => columnAt A x ≠ columnAt B x
  let E := homology B \ homology A
  have maps (p : X × X) (hp : p ∈ E) : p.1 ∈ D := by
    rcases Finset.mem_sdiff.mp hp with ⟨b,a⟩
    simp only [homology, Finset.mem_filter, Finset.mem_univ, true_and] at b a
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, fun h => a ⟨b.1, h.symm ▸ b.2⟩⟩
  have inj (x : X) :
      (E.filter fun p => p.1 = x).card ≤ (columnAt B x).card - 1 := by
    rw [← Finset.card_erase_of_mem (atMem hb x).2]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨he,hx⟩
      have b := (Finset.mem_sdiff.mp he).1
      have z := (Finset.mem_filter.mp b).2
      rw [← hx]
      exact Finset.mem_erase.mpr ⟨Ne.symm z.1,z.2⟩
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
  have size (x : X) : (columnAt B x).card ≤ n := by
    have h := (hb.2.1 _ (atMem hb x).1).2
    rw [← Fintype.card_fin n, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn rows.row (fun _ _ => Finset.mem_univ _) h
  have h1 : E.card ≤ ∑ x ∈ D, ((columnAt B x).card - 1) := by
    have e := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) maps (fun _ => 1 : X × X → ℕ)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at e
    rw [← e]
    exact Finset.sum_le_sum fun x _ => inj x
  have h2 : E.card ≤ (n - 1) * D.card := by
    apply h1.trans
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => Nat.sub_le_sub_right (size x) 1
  unfold missingPairs
  constructor <;> apply div_le_div_of_nonneg_right _ (by norm_num)
  · exact_mod_cast h1
  · exact_mod_cast h2

end Decoding
