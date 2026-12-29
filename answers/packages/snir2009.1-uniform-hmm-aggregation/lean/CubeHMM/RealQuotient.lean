module

public import CubeHMM.BeamDefs
public import CubeHMM.Dynamics

@[expose] public section

namespace CubeHMM

variable {X Q : Type*} [Fintype X] [DecidableEq Q]

theorem lump_add (q : X → Q) (p t : X → ℝ) (c : Q) :
    lump q (fun y => p y + t y) c = lump q p c + lump q t c := by
  simp only [lump, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun y _ => by split <;> simp)

theorem lump_sum {J : Type*} [Fintype J] (q : X → Q) (p : J → X → ℝ) (c : Q) :
    lump q (fun y => ∑ j, p j y) c = ∑ j, lump q (p j) c := by
  unfold lump
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => by split <;> simp_all)

theorem lump_point [DecidableEq X] (q : X → Q) (x : X) (v : ℝ) (c : Q) :
    lump q (fun y => if x = y then v else 0) c = if q x = c then v else 0 := by
  unfold lump
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem event_row_lift {J : Type*} [Fintype J] [DecidableEq X]
    (q : X → Q) (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x)) (w : J → ℝ) (x : X) :
    lump q (realRow F w x) = realRow G w (q x) := by
  funext c
  unfold realRow
  rw [lump_add, lump_point, lump_sum q (fun j y => if F j x = y then w j else 0)]
  simp only [lump_point, hg]

variable [Fintype Q]

theorem lump_pairing (q : X → Q) (p : X → ℝ) (v : Q → ℝ) :
    (∑ c, lump q p c * v c) = ∑ x, p x * v (q x) := by
  simp only [lump, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => by simp [ite_mul])

theorem advance_quotient (q : X → Q) (a : Frame X) (b : Frame Q)
    (h : compatibleSite q a b) (p : X → ℝ) :
    lump q (advance a p) = advance b (lump q p) := by
  funext c
  have row (x : X) :
      lump q (fun y => p x * a.move x y * a.emit y) c = p x * b.move (q x) c * b.emit c := by
    rw [← h.2 x]
    simp only [lump, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : q y = c <;> simp [hy, h.1]
  calc
    lump q (advance a p) c = lump q (fun y => ∑ x, p x * a.move x y * a.emit y) c := by
      simp [lump, advance, Finset.sum_mul]
    _ = ∑ x, lump q (fun y => p x * a.move x y * a.emit y) c :=
      lump_sum q (fun x y => p x * a.move x y * a.emit y) c
    _ = advance b (lump q p) c := by
      simp only [row, advance, ← Finset.sum_mul, lump_pairing q p (fun d => b.move d c)]

theorem full_quotient (q : X → Q) (r : List (Frame X)) (s : List (Frame Q))
    (h : List.Forall₂ (compatibleSite q) r s) (p : X → ℝ) :
    full r p = full s (lump q p) := by
  induction h generalizing p with
  | nil => simpa [full] using (lump_pairing q p (fun _ => 1)).symm
  | cons h _ ih =>
    rw [full, full, ih, advance_quotient _ _ _ h]

end CubeHMM
