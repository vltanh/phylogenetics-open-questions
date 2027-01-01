module

public import HammingPartitions.Decision

@[expose] public noncomputable section

namespace HammingPartitions

private theorem anchor_value {n k r : ℕ} (i : Fin n) (z : Word k r)
    (x : Alignment n k r) : anchorChange i z x i = z := by
  funext t
  exact Equiv.swap_apply_left _ _

private theorem anchor_undo {n k r : ℕ} (i : Fin n) (z : Word k r)
    (x : Alignment n k r) : anchorChange i (x i) (anchorChange i z x) = x := by
  funext j t
  simp only [anchorChange, Equiv.swap_apply_left]
  rw [Equiv.swap_comm (z t) (x i t), Equiv.swap_apply_self]

private theorem anchor_mass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (c : Ω → Prop)
    [DecidablePred c] : mass p c = ∑ x with c x, p x := by
  unfold mass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : c x <;> simp [h]

/-- Relabelling the anchor to a prescribed word gives one preimage of equal
mass for each possible original word. Paper `lem:anchor`. -/
theorem anchor_simulation {n k r : ℕ} (p : Alignment n k r → ℝ)
    (hp : orbitInvariant p) (i : Fin n) (z : Word k r) (y : Alignment n k r) :
    mass p (fun x => anchorChange i z x = y) =
      if y i = z then (r : ℝ) ^ k * p y else 0 := by
  rw [anchor_mass]
  by_cases h : y i = z
  · rw [ite_eq_left h]
    calc
      _ = ∑ _ : Word k r, p y := by
        refine Finset.sum_bij' (fun x _ => x i) (fun w _ => anchorChange i w y)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
        · intro w _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ anchor_undo i w y⟩
        · intro x hx
          rw [← (Finset.mem_filter.mp hx).2, anchor_undo]
        · exact fun w _ => anchor_value i w y
        · intro x hx
          apply hp
          rw [← (Finset.mem_filter.mp hx).2]
          exact ⟨Equiv.refl _, fun t => Equiv.swap (x i t) (z t), fun _ _ => rfl⟩
      _ = _ := by simp [Word]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x hx
    have he : anchorChange i z x = y := (Finset.mem_filter.mp hx).2
    exact (h (he ▸ anchor_value i z x)).elim

end HammingPartitions
