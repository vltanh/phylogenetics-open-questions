module

public import CubeHMM.Envelope

@[expose] public section

namespace CubeHMM

/-- A strict gain certified by disjoint likelihood intervals. -/
theorem strict_gain {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : List (Frame X)) (s : List (Frame Y)) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (h : estimate Frame.hi r p < estimate Frame.lo s q) :
    full r p < full s q := by
  exact lt_of_le_of_lt (beam_interval r p hp).2 (lt_of_lt_of_le h (beam_interval s q hq).1)

/-- A menu may include different topologies with different hidden state spaces.
The upper bound for each rival gives a separate regret certificate. -/
theorem best_lower {C : Type*} {X : C → Type*}
    [∀ c, Fintype (X c)] [∀ c, DecidableEq (X c)]
    (r : ∀ c, List (Frame (X c))) (p : ∀ c, X c → ℝ)
    (hp : ∀ c x, 0 ≤ p c x) (M : Finset C) (hn : M.Nonempty) :
    ∃ w ∈ M, ∀ c ∈ M,
      estimate Frame.lo (r c) (p c) ≤ estimate Frame.lo (r w) (p w) ∧
      full (r c) (p c) - full (r w) (p w) ≤
        estimate Frame.hi (r c) (p c) - estimate Frame.lo (r w) (p w) ∧
      full (r c) (p c) - full (r w) (p w) ≤
        estimate Frame.hi (r c) (p c) - estimate Frame.lo (r c) (p c) := by
  obtain ⟨w, hw, hm⟩ := Finset.exists_max_image M
    (fun c => estimate Frame.lo (r c) (p c)) hn
  refine ⟨w, hw, fun c hc => ⟨hm c hc, ?_, ?_⟩⟩
  · exact sub_le_sub (beam_interval (r c) (p c) (hp c)).2
      (beam_interval (r w) (p w) (hp w)).1
  · exact sub_le_sub (beam_interval (r c) (p c) (hp c)).2
      ((hm c hc).trans (beam_interval (r w) (p w) (hp w)).1)

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem sparse_update (a : Frame X) (p : X → ℝ) (edge : X → Finset X)
    (h : ∀ x y, a.move x y ≠ 0 → y ∈ edge x) (y : X) :
    advance a (restrictMass a.active p) y =
      (∑ x ∈ a.active, p x * a.move x y) * a.emit y ∧
    (y ∉ frontier a.active edge → advance a (restrictMass a.active p) y = 0) := by
  have hsum : advance a (restrictMass a.active p) y =
      (∑ x ∈ a.active, p x * a.move x y) * a.emit y := by
    simp [advance, restrictMass, ite_mul, Finset.sum_ite_mem]
  refine ⟨hsum, ?_⟩
  intro hn
  rw [hsum]
  have h0 (x : X) (hx : x ∈ a.active) : p x * a.move x y = 0 := by
    have hm : a.move x y = 0 := by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨x, hx, h x y hne⟩)
    rw [hm, mul_zero]
  rw [Finset.sum_eq_zero h0, zero_mul]

omit [Fintype X] in
theorem frontier_bound (A : Finset X) (edge : X → Finset X) (d : ℕ)
    (h : ∀ x ∈ A, (edge x).card ≤ d) :
    (frontier A edge).card ≤ A.card * d := by
  exact Finset.card_biUnion_le_card_mul A edge d h

theorem cube_frontier {I : Type*} [Fintype I] [DecidableEq I] (A : Finset (Cube I)) :
    (frontier A nextCodes).card ≤ A.card * (Fintype.card I + 1) := by
  apply frontier_bound
  intro x _
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)

theorem prod_le_prod_real {I : Type*} (s : Finset I) (f g : I → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (h i) ih (Finset.prod_nonneg fun j _ => h₀ j) ((h₀ i).trans (h i))

/-- Condition on the internal states. Uniform bounds on local factors give
an emission envelope without enumerating displayed trees. -/
theorem mixture_interval {I Z : Type*} [Fintype I] [Fintype Z] (w : Z → ℝ)
    (f : Z → I → ℝ) (l u : I → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (hl : ∀ i, 0 ≤ l i) (hf : ∀ z i, l i ≤ f z i ∧ f z i ≤ u i) :
    (∏ i, l i) ≤ ∑ z, w z * (∏ i, f z i) ∧
      (∑ z, w z * (∏ i, f z i)) ≤ ∏ i, u i := by
  have h₁ : (∑ z, w z * (∏ i, l i)) ≤ ∑ z, w z * (∏ i, f z i) :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (prod_le_prod_real _ l (f z) hl (fun i => (hf z i).1)) (hw z)
  have h₂ : (∑ z, w z * (∏ i, f z i)) ≤ ∑ z, w z * (∏ i, u i) :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (prod_le_prod_real _ (f z) u (fun i => (hl i).trans (hf z i).1)
        (fun i => (hf z i).2)) (hw z)
  rw [← Finset.sum_mul, hs, one_mul] at h₁
  conv_rhs at h₂ => rw [← Finset.sum_mul, hs, one_mul]
  exact ⟨h₁, h₂⟩

end CubeHMM
