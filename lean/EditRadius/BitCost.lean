module

public import EditRadius.Binary

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem bit_cost (r : ℕ) (v w : Bits r) (h : w ≠ v) :
    lev (binary r w) (binary r (fun j => !(v j))) ≤ r := by
  obtain ⟨j, diff⟩ := Function.ne_iff.mp h
  let f := toBits w
  let g := toBits (fun i => !(v i) : Bits r)
  have agree : f j.val = g j.val := by
    simpa [f, g, toBits, j.isLt] using Bool.eq_not_of_ne diff
  have zero (W : Word) : lev W W = 0 :=
    Nat.eq_zero_of_le_zero ((lev_iff ..).mpr (Path.refl W 0))
  have cost (a b : Bool) : lev (panel r a) (panel r b) ≤ 1 := by
    unfold panel
    exact (keep_flanks ..).trans (lev_max [a.toNat] [b.toNat])
  have bound (n : ℕ) :
      lev (blocks r f n) (blocks r g n) + (if j.val < n then 1 else 0) ≤ n := by
    induction n with
    | zero => simp [blocks, zero]
    | succ n ih =>
      rw [blocks, blocks]
      refine (Nat.add_le_add_right (lev_append ..) _).trans ?_
      by_cases eq : n = j.val
      · subst n
        simpa [agree, zero] using ih
      have := cost (f n) (g n)
      split_ifs at ih ⊢ <;> omega
  simpa [j.isLt, binary, f, g] using bound (r+1)

end EditRadius
