module

public import SequenceML.Merges

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


/-- `lem:fuel` Recursion past the maximum number of mergers leaves the finite-edge and ancestral integrals unchanged. -/
theorem Proof.full_integrals {n s : ℕ} (c : Clock) (x : Alignment n s) (V : Forest n → Trace n → ℝ)
    (k d : ℕ) (F : Forest n) (h : F.length ≤ k+1) (t : ℝ) (tr : Trace n) :
    finiteEdge c V (k+d) F t tr = finiteEdge c V k F t tr ∧
    ancestral c x (k+d) F tr = ancestral c x k F tr := by
  induction k generalizing F tr t with
  | zero =>
    have e : count F = 0 := Nat.choose_eq_zero_of_lt (show F.length < 2 by omega)
    have f : mergers F = [] := List.length_eq_zero_iff.mp ((Proof.merger_bound x F).1.trans e)
    cases d <;> simp [finiteEdge,ancestral,e,f]
  | succ k ih =>
    have b (G : Forest n) (w : G ∈ mergers F) : G.length ≤ k+1 := by
      have z := ((Proof.merger_bound x F).2 G w).1
      omega
    rw [Nat.succ_add]
    constructor
    · rw [finiteEdge,finiteEdge]
      congr 2
      refine List.map_congr_left fun G e => ?_
      simp only [fun u => (ih G (b G e) (t-u) (segment c F u tr)).1]
    rw [ancestral,ancestral]
    split
    · rfl
    apply congrArg List.sum
    refine List.map_congr_left fun G e => ?_
    simp only [fun u => (ih G (b G e) t (segment c F u tr)).2]

end
end SequenceML
