module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

def reachableList {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ) (x y : Level q) : Prop :=
  0 < forest b M n x (fun t => if t = y then 1 else 0)

private theorem test_pos {p : Prop} [Decidable p] :
    0 < (if p then (1 : ℝ) else 0) ↔ p := by
  by_cases h : p <;> simp [h]

private theorem draw_nonneg {q : ℕ} {M : Channel q} (hM : Stochastic M) (x : Level q)
    {f : Level q → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ draw M x f := by
  induction x generalizing f with
  | nil => exact hf []
  | cons i x ih =>
    rw [draw]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j)
      (ih (f := fun y => f (j :: y)) fun _ => hf _)

private theorem positive_draw {q : ℕ} {M : Channel q} (hM : Stochastic M) (x : Level q)
    (f : Level q → ℝ) (hf : ∀ y, 0 ≤ f y) :
    0 < draw M x f ↔ ∃ y, List.Forall₂ (fun i j => 0 < M i j) x y ∧ 0 < f y := by
  induction x generalizing f with
  | nil => simp [draw]
  | cons i x ih =>
    have ht (j : Fin q) := draw_nonneg hM x (f := fun y => f (j :: y)) fun _ => hf _
    rw [draw, Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hM.1 i j) (ht j))]
    constructor
    · rintro ⟨j, -, hj⟩
      obtain ⟨y, hxy, hy⟩ := (ih (fun y => f (j :: y)) fun _ => hf _).mp
        (pos_of_mul_pos_right hj (hM.1 i j))
      exact ⟨j :: y, .cons (pos_of_mul_pos_left hj (ht j)) hxy, hy⟩
    · rintro ⟨y, hxy, hy⟩
      obtain ⟨j, z, hj, hxz, rfl⟩ := List.forall₂_cons_left_iff.mp hxy
      exact ⟨j, Finset.mem_univ _, mul_pos hj
        ((ih (fun t => f (j :: t)) fun _ => hf _).mpr ⟨z, hxz, hy⟩)⟩

private theorem forest_nonneg {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ)
    (x : Level q) {f : Level q → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ forest b M n x f := by
  rw [← forest_const hM b n x 0]
  exact forest_mono hM b n x fun t _ => hf t

theorem positive_forest {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ)
    (x : Level q) (f : Level q → ℝ) (hf : ∀ t, 0 ≤ f t) :
    0 < forest b M n x f ↔ ∃ y, reachableList b M n x y ∧ 0 < f y := by
  induction n generalizing x with
  | zero => simp [reachableList, forest, test_pos]
  | succ n ih =>
    have hstep (g : Level q → ℝ) (hg : ∀ t, 0 ≤ g t) :
        0 < forest b M (n+1) x g ↔
          ∃ z, List.Forall₂ (fun i j => 0 < M i j) (offspring b x) z ∧
            0 < forest b M n z g := by
      rw [forest]
      exact positive_draw hM _ _ fun z => forest_nonneg hM b n z hg
    have hr (y : Level q) : reachableList b M (n+1) x y ↔
        ∃ z, List.Forall₂ (fun i j => 0 < M i j) (offspring b x) z ∧
          reachableList b M n z y :=
      hstep (fun t => if t = y then 1 else 0) fun _ => ite_nonneg zero_le_one le_rfl
    rw [hstep f hf]
    simp_rw [ih, hr]
    constructor
    · rintro ⟨z, hxz, y, hzy, hy⟩
      exact ⟨y, ⟨z, hxz, hzy⟩, hy⟩
    · rintro ⟨y, ⟨z, hxz, hzy⟩, hy⟩
      exact ⟨z, hxz, y, hzy, hy⟩

theorem reach_cut {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n k : ℕ)
    (x y : Level q) :
    reachableList b M (n+k) x y ↔
      ∃ z, reachableList b M n x z ∧ reachableList b M k z y := by
  rw [reachableList, forest_split]
  exact positive_forest hM b n x _ fun z =>
    forest_nonneg hM b k z fun _ => ite_nonneg zero_le_one le_rfl

theorem reach_append {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ)
    (x y z : Level q) :
    reachableList b M n (x++y) z ↔
      ∃ u v, reachableList b M n x u ∧ reachableList b M n y v ∧ z = u++v := by
  rw [reachableList, forest_append hM, positive_forest hM b n x _ (fun _ =>
    forest_nonneg hM b n y fun _ => ite_nonneg zero_le_one le_rfl)]
  refine exists_congr fun u => ?_
  rw [exists_and_left]
  apply and_congr_right
  intro _
  rw [positive_forest hM b n y _ (fun _ => ite_nonneg zero_le_one le_rfl)]
  simp only [test_pos, eq_comm]

end CriticalCensus
