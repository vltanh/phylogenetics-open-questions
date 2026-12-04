import BackboneSplits.Defs

namespace BackboneSplitsProof

open BackboneSplits

variable {α : Type*} [DecidableEq α]
variable {V C : Finset α} {anchor : α} {B : SplitFamily α}
variable {A : α → SplitFamily α}

/-- Theorem 1, union over all independently admissible extensions. -/
theorem candidates_eq_union (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (s : Finset α) :
    s ∈ candidates V C B A ↔ ∃ T : SplitFamily α, Admissible V C anchor B A T ∧ s ∈ T := by
  sorry

/-- Theorem 1, exact feasible class under connected choices. -/
theorem candidates_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {T : SplitFamily α} (hT : Binary V anchor T) :
    T ⊆ candidates V C B A ↔ Admissible V C anchor B A T := by
  sorry

/-- Theorem 1, the finer sum bound implies the displayed width bound. -/
theorem width_bound (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x)) {w : ℕ}
    (hw : ∀ e ∈ B, (Hanging V C A e).card ≤ w) :
    (candidates V C B A).card ≤ (2 * C.card - 3) * (2 ^ (w + 1) - 1) := by
  sorry

/-- Proposition 2, all combinations of hull placements are simultaneously feasible. -/
theorem simultaneous_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (F : α → Finset α) (hF : ∀ x ∈ V \ C, F x ∈ B ∧ Hull (A x) (F x)) :
    ∃ T : SplitFamily α, Binary V anchor T ∧ restrict V C anchor T = B ∧
      T ⊆ candidates V C B A ∧ ∀ x ∈ V \ C, Attaches T C x (F x) := by
  sorry

/-- Proposition 2, feasible placements cannot be outside the respective hull. -/
theorem feasible_inside_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {T : SplitFamily α} (hT : Binary V anchor T) (hX : T ⊆ candidates V C B A)
    {x : α} (hx : x ∈ V \ C) {f : Finset α} (hf : Attaches T C x f) :
    Hull (A x) f := by
  sorry

/-- Lemma 3, inverse images of individual restricted edges are connected. -/
theorem projection_connected (hB : Binary C anchor B) {S : Finset α} (hS : S ⊆ C)
    (hcard : 3 ≤ S.card) {x b : α} (hx : x ∉ C) (hb : b ∈ S) {d : Finset α}
    (hd : d ∈ restrict C S b B) :
    EdgeConnected B (preimage C S anchor b x B d) := by
  sorry

/-- Proposition 4, all side assignments survive when each outside leaf
    can attach only at the same edge. -/
theorem fixed_edge_lower (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {e : Finset α} (he : e ∈ B) (hfixed : ∀ x ∈ V \ C, A x = {e}) :
    2 ^ (V \ C).card ≤ (candidates V C B A).card := by
  sorry

/-- Theorem 5, integer score domination in the quartet padding reduction. -/
theorem dominates (u v a b L : ℕ) (hs : v < u) (ha : a ≤ L) (hb : b ≤ L) :
    (L + 1) * v + b < (L + 1) * u + a := by
  have hv : v + 1 ≤ u := hs
  calc
    (L + 1) * v + b ≤ (L + 1) * v + L := Nat.add_le_add_left hb _
    _ < (L + 1) * (v + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ (L + 1) * u + a := by
      exact (Nat.mul_le_mul_left (L + 1) hv).trans (Nat.le_add_right _ _)

end BackboneSplitsProof
