module

public import RareLandscape.Defs

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*}

lemma jump_zero (Q : Matrix S S ℝ) (g : S) : JumpDistance Q g g = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {k | JumpWalk Q g g k}) (.nil g))

lemma walk_append {Q : Matrix S S ℝ} {g h j : S} {m n : ℕ}
    (u : JumpWalk Q g h m) (v : JumpWalk Q h j n) : JumpWalk Q g j (m+n) := by
  induction u with
  | nil => simpa
  | cons a b _ ih =>
    rw [Nat.succ_add]
    exact .cons a b (ih v)

variable [Fintype S] [DecidableEq V]
variable (P : Truth S X V) (F : Fit S P.pi)
include P F

lemma jump_shortest (g h : S) : JumpWalk F.Q g h (JumpDistance F.Q g h) :=
  Nat.sInf_mem (s := {k | JumpWalk F.Q g h k}) (F.connected g h)

lemma reverse_walk {g h : S} {m : ℕ} (u : JumpWalk F.Q g h m) : JumpWalk F.Q h g m := by
  induction u with
  | nil => exact .nil _
  | @cons g i h _ a b _ ih =>
    have hi := mul_pos (P.positive g) b
    rw [F.reversible g i] at hi
    exact walk_append ih (.cons a.symm (pos_of_mul_pos_right hi (P.positive i).le) (.nil _))

lemma jump_symm (g h : S) : JumpDistance F.Q g h = JumpDistance F.Q h g :=
  le_antisymm (Nat.sInf_le (reverse_walk P F (jump_shortest P F h g)))
    (Nat.sInf_le (reverse_walk P F (jump_shortest P F g h)))

lemma jump_triangle (g h j : S) :
    JumpDistance F.Q g j ≤ JumpDistance F.Q g h + JumpDistance F.Q h j :=
  Nat.sInf_le (walk_append (jump_shortest P F g h) (jump_shortest P F h j))

lemma jump_metric : IsDistance (fun g h => (JumpDistance F.Q g h : ℝ)) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, ?_, fun g h => congrArg _ (jump_symm P F g h), ?_⟩
  · intro g h
    rw [Nat.cast_eq_zero]
    refine ⟨fun H => ?_, fun H => H ▸ jump_zero F.Q g⟩
    have u := jump_shortest P F g h
    rw [H] at u
    cases u
    rfl
  · intro g h j
    dsimp
    exact_mod_cast jump_triangle P F g h j

variable [DecidableEq S]

lemma jump_coeff_rev (g h : S) :
    P.pi g * JumpCoefficient F.Q g h = P.pi h * JumpCoefficient F.Q h g := by
  have aux (n : ℕ) (i j : S) : P.pi i * (F.Q^n) i j = P.pi j * (F.Q^n) j i := by
    induction n generalizing i j with
    | zero =>
      by_cases h : i = j
      · subst j; rfl
      simp [h, Ne.symm h]
    | succ n ih =>
      conv_lhs => rw [pow_succ']
      conv_rhs => rw [pow_succ]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, F.reversible i k, mul_right_comm, ih k j]
      ring
  simp only [JumpCoefficient, jump_symm P F g h, ← mul_div_assoc, aux _ g h]

variable [Fintype X] [DecidableEq X]
omit P F in
lemma weight_edge (P : Truth S X V) (y : Pattern X S) (hy : y ∈ SinglePatterns P) :
    ∃ e ∈ P.topology.arcs, ∃ g h : S, g ≠ h ∧ EdgePattern P.topology e g h = y := by
  classical
  have h := (mem_filter.mp hy).2
  change 0 < Weight P y at h
  by_contra! hn
  have he : Weight P y = 0 := by
    refine sum_eq_zero fun e he => sum_eq_zero fun g _ => sum_eq_zero fun h _ => ?_
    rw [ite_eq_right (fun hh => hn e he g h hh.1 hh.2)]
  exact h.ne' he

end RareLandscapeProof
