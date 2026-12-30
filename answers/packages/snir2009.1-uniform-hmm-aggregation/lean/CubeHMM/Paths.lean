module

public import CubeHMM.Decoding

@[expose] public section

namespace CubeHMM

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem walks_length (n : ℕ) (xs : List X) :
    xs ∈ walks n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [walks]
  | succ n ih =>
    cases xs with
    | nil => simp [walks]
    | cons y ys => simp [walks, ih]

theorem sum_walks (n : ℕ) (f : List X → ℝ) :
    (∑ xs ∈ walks (n + 1), f xs) = ∑ x, ∑ xs ∈ walks n, f (x :: xs) := by
  rw [walks, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun x _ => Finset.sum_image (by
      intro a _ b _ h
      exact (List.cons.inj h).2))
  · intro x _ y _ h
    rw [Function.onFun, Finset.disjoint_left]
    intro l hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    exact h (List.cons.inj (ha.trans hb.symm)).1

omit [DecidableEq X] in
theorem path_zero (r : List (Frame X)) (x : X) (xs : List X) :
    pathWeight r (fun _ => 0) x xs = 0 := by
  induction r generalizing x xs with
  | nil => cases xs <;> simp [pathWeight]
  | cons a r ih => cases xs <;> simp [pathWeight, ih]

omit [DecidableEq X] in
theorem path_sum {Y : Type*} [Fintype Y] (r : List (Frame X)) (q : Y → X → ℝ)
    (x : X) (xs : List X) :
    pathWeight r (fun z => ∑ y, q y z) x xs = ∑ y, pathWeight r (q y) x xs := by
  induction r generalizing q x xs with
  | nil => cases xs <;> simp [pathWeight]
  | cons a r ih =>
    cases xs with
    | nil => simp [pathWeight]
    | cons z zs =>
      simp only [pathWeight, Finset.sum_mul]
      exact ih (fun y w => q y x * a.move x w * a.emit w) z zs

theorem push_path (cut : Bool) (a : Frame X) (r : List (Frame X)) (p : X → ℝ)
    (y : X) (ys : List X) :
    (∑ x, maskPath cut (a :: r) p x (y :: ys)) =
      maskPath cut r (advance a (if cut then restrictMass a.active p else p)) y ys := by
  classical
  let q (x z : X) := (if cut then restrictMass a.active p else p) x *
      a.move x z * a.emit z
  have ha : advance a (if cut then restrictMass a.active p else p) =
      fun z => ∑ x, q x z := by
    funext z
    simp [advance, q, Finset.sum_mul]
  rw [ha]
  unfold maskPath
  rw [path_sum]
  by_cases hy : cut = false ∨ survives r y ys
  · rw [ite_eq_left hy]
    apply Finset.sum_congr rfl
    intro x _
    cases cut with
    | false => simp [pathWeight, q]
    | true =>
      have hr : survives r y ys := by simpa using hy
      by_cases hx : x ∈ a.active <;>
        simp [pathWeight, survives, q, restrictMass, hx, hr, path_zero]
  · simp [survives, (not_or.mp hy).1, (not_or.mp hy).2]

theorem forward_paths (cut : Bool) (r : List (Frame X)) (p : X → ℝ) :
    (∑ x, ∑ xs ∈ walks r.length, maskPath cut r p x xs) =
      if cut then retained r p else full r p := by
  induction r generalizing p with
  | nil => simp [walks, maskPath, pathWeight, survives, full, retained, estimate]
  | cons a r ih =>
    rw [List.length_cons]
    simp only [sum_walks]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext y
      rw [Finset.sum_comm]
    simp only [push_path, ih]
    cases cut <;> simp [retained_cons, full]

end CubeHMM
