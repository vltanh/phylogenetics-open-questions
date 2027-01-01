module

public import EditRadius.Distance
public import EditRadius.Copies

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- Replacing a split piece by its compared power makes that part of the comparison an identity.
The comparison pays for the distance on the remaining pieces and the replacement fees. -/
private theorem split_estimate {q n : ℕ} {U A : Fin q → Word} {c : Fin q → ℕ}
    {S : Finset (Fin q)} {X T Z : Word} (split : SplitAt U A c S X T Z n) :
    lev T Z + (∑ i ∈ S, lev (A i) (copies (U i) (c i))) ≤ n ∧
    ∀ i ∈ S, (U i).length * c i ≤ (A i).length + n := by
  induction split with
  | fixed path => simpa using (lev_iff ..).mpr path
  | @piece i h j v f n ha hc path =>
    have full := ((Path.refl (copies (U i) h) 0).append path).append
      (Path.refl (copies (U i) j) 0)
    rw [Nat.zero_add, Nat.add_zero, copies_append, copies_append, ← hc, ← ha] at full
    have fee : lev (A i) (copies (U i) (c i)) ≤ n :=
      (lev_symm ..).trans_le ((lev_iff ..).mpr full)
    have same : lev (copies (U i) v) (copies (U i) v) ≤ 0 :=
      (lev_iff ..).mpr (Path.refl _ 0)
    rw [sum_singleton]
    refine ⟨by omega, ?_⟩
    have bound := (lev_band (A i) (copies (U i) (c i))).2.trans (Nat.add_le_add_left fee _)
    simpa [copies, Nat.mul_comm] using bound
  | @cat s t x y u v a b n m disj _ _ left right =>
    rw [sum_union disj]
    have := lev_append u a v b
    refine ⟨by omega, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (left.2 i hi).trans (Nat.add_le_add_left (Nat.le_add_right n m) _)
    · exact (right.2 i hi).trans (Nat.add_le_add_left (Nat.le_add_left m n) _)

/-- Lemma `lem:clean`. The exponents of a split comparison give an admissible vector
whose distance and fees fit within the original comparison cost. -/
theorem clean_bound {I K : Type} (N : Node I K) (D E r : ℕ)
    (hf : fits N.U N.A D E r) (X T : Word) (h : cleanRow N X T r) :
    upperCost (restrictTo N.Z E) (penalty (gapFee N.U N.A E)) T ≤ lev T X := by
  obtain ⟨hr, c, split⟩ := h
  obtain ⟨cost, bound⟩ := split_estimate split
  have cap (i : Fin N.q) : c i ≤ E := by
    obtain ⟨pos, _, len⟩ := hf.2.2 i
    calc
      c i ≤ (N.U i).length * c i := Nat.le_mul_of_pos_left _ pos
      _ ≤ (N.A i).length + lev T X := bound i (mem_univ i)
      _ ≤ (N.A i).length + r := Nat.add_le_add_left hr _
      _ ≤ E := len
  let e : VectorOf N.q E := fun i => ⟨c i, Nat.lt_succ_of_le (cap i)⟩
  unfold upperCost
  refine le_trans ?_ cost
  exact Nat.sInf_le ⟨e, rfl⟩

end EditRadius
