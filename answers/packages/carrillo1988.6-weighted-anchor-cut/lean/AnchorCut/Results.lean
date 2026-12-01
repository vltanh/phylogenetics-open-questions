module
public import AnchorCut.Defs
public section
noncomputable section
namespace AnchorCut

theorem capacity_nonnegative (x : R → α) (e : Edge R α) (hd : metricCost e.d) :
    0 ≤ capacity e x := by
  have h := hd.2.2.2 (some (x e.u)) none (some (x e.v))
  unfold capacity base
  linarith

theorem snap_pair {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (a b : X) (B C : ℝ) (hc : 0 ≤ C) :
    B + (if f a = f b then 0 else C) ≤ B + (if a = b then 0 else C) := by
  by_cases h : a = b
  · simp [h]
  · by_cases e : f a = f b <;> simp [h,e,hc]

theorem normalization [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (hd : ∀ i, metricCost (d i)) (he : ∀ e ∈ E, metricCost e.d)
    (rep : α → Fin p) (hr : ∀ j, s (rep (s j)) = s j) (fallback : Fin p)
    (A : Placement R p W) :
    ∃ f : R → Fin p, (∀ i, rep (s (f i)) = f i) ∧ score s x d E (canonical f) ≤ score s x d E A := by
  -- Apply the same map to all occupied singleton columns, including the
  -- off-anchor ones, so already coincident singleton pairs remain together.
  classical
  let g : Fin W → Fin p := fun c => if h : ∃ j, A.anchor j = c then
    rep (s (Classical.choose h)) else rep (s fallback)
  refine ⟨g ∘ A.singleton, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    unfold g
    split <;> rw [hr]
  · sorry

theorem canonical_score [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (hd : ∀ i, metricCost (d i)) (he : ∀ e ∈ E, metricCost e.d)
    (f : R → Fin p) : score s x d E (canonical f) = energy s x d E f := by
  -- The anchor contributes unary, while the two singleton placements are
  -- either a single substitution or the two independent gap costs.
  sorry

theorem binary_cut [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (a b : Fin p) (hab : a ≠ b) (side : R → Bool) :
    energy s x d E (fun i => if side i then a else b) =
      (E.map (fun e => base e x)).sum + network s x d E a b side := by
  classical
  induction E with
  | nil =>
    simp [energy,network]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases h : side i <;> simp [h]
  | cons e es ih =>
    have hcol : (if (if side e.u then a else b) = (if side e.v then a else b)
        then (0 : ℝ) else capacity e x) =
        (if side e.u = side e.v then 0 else capacity e x) := by
      cases hu : side e.u <;> cases hv : side e.v <;> simp [hab, Ne.symm hab]
    simp only [energy,network,List.map_cons,List.sum_cons] at ih ⊢
    rw [hcol]
    linarith

theorem two_approximation (cost opt B : ℝ) (hB : 0 ≤ B) (rounding : cost ≤ 2*opt) :
    B + cost ≤ 2*(B+opt) := by linarith

/-- One isolating contraction on an actual graph preserves an optimum. -/
theorem isolating_normalization (G : Graph n) (T : Fin 3 → Fin n) (i : Fin 3)
    (X : Finset (Fin n)) (hi : T i ∈ X) (ho : ∀ j, j ≠ i → T j ∉ X)
    (minimum : ∀ Y : Finset (Fin n), T i ∈ Y → (∀ j, j ≠ i → T j ∉ Y) →
      boundary G X ≤ boundary G Y) (f : Fin n → Fin 3) (hf : feasible T f) :
    feasible T (fun v => if v ∈ X then i else f v) ∧
      cut G (fun v => if v ∈ X then i else f v) ≤ cut G f := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [ho j h,hf j]
  · -- Compare the boundary of X with its intersection with the i-colored part.
    sorry

theorem partition_boundaries (G : Graph n) (f : Fin n → Fin 3) :
    (∑ i : Fin 3, boundary G (Finset.univ.filter (fun v => f v = i))) = 2 * cut G f := by
  induction G with
  | nil => simp [cut,boundary]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp [cut,boundary,Fin.sum_univ_three] at ih ⊢
    generalize hu : f u = a
    generalize hv : f v = b
    fin_cases a <;> fin_cases b <;> simp_all <;> omega

theorem degree_sum (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3)
    (hw : feasible T f) (reduced : ∀ i (X : Finset (Fin n)), T i ∈ X →
      (∀ j, j ≠ i → T j ∉ X) → degree G (T i) ≤ boundary G X) :
    (∑ i, degree G (T i)) ≤ 2 * cut G f := by
  rw [← partition_boundaries G f]
  apply Finset.sum_le_sum
  intro i _
  apply reduced
  · simp [hw i]
  · intro j hji
    simp [hw j,hji]

theorem recolor_cost (G : Graph n) (f : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    cut G (Function.update f v a) ≤ cut G f + degree G v := by
  induction G with
  | nil => simp [cut,degree]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    simp only [cut,degree] at ih ⊢
    by_cases hx : x = v <;> by_cases hy : y = v <;>
      simp [List.filter_cons,Function.update,hx,hy] at * <;>
      split_ifs at * <;> simp_all <;> omega

theorem pin_value (i z : Fin 3) :
    pin i z z = 2 + (if i = 0 then 0 else 1) + (if z = i then 0 else 1) ∧
      ∀ y : Fin 3, pin i z z ≤ pin i y z := by
  revert i z
  decide

theorem graph_edge_value (a b : Fin 3) :
    (∀ y : Fin 3, 2*(if a = b then 0 else 1) ≤
      2*(if a = y then 0 else 1) + 2*(if b = y then 0 else 1)) ∧
    2*(if a = b then 0 else 1) = 2*(if a = a then 0 else 1) + 2*(if b = a then 0 else 1) := by
  revert a b
  decide

theorem auxiliary_minimum (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3) :
    (∃ l : HardRow G T → Fin 3, (∀ v, l (.inl v) = f v) ∧
      hardScore G T (canonical l) = (penalized G T f : ℝ)) ∧
    (∀ l : HardRow G T → Fin 3, (∀ v, l (.inl v) = f v) →
      (penalized G T f : ℝ) ≤ hardScore G T (canonical l)) := by
  -- Select the label of the first endpoint for each subdivision row, and the
  -- label of its terminal for each private pin. Sum the two local identities.
  sorry

theorem decoded (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T)
    (A : Placement (HardRow G T) 3 W) :
    ∃ f : Fin n → Fin 3, feasible T f ∧
      (terminalBase G T : ℝ) + 2 * (cut G f : ℝ) ≤ hardScore G T A := by
  -- Normalize A. Recolor each wrong terminal; at most degree G (T i) incident
  -- edge labels change, paid for by the saved pin penalties.
  sorry

theorem hardness_identity (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T) :
    hardOpt G T = (terminalBase G T : ℝ) + 2 * (cutOpt G T : ℝ) := by
  -- Lower bound by decoded; lift a minimizing cut labeling with auxiliary_minimum.
  sorry

theorem reduction_constants (K B cap k c : ℝ) (hB : B ≤ 6*cap) (hcap : cap ≤ 2*K)
    (hdec : B+2*k ≤ c) : B+2*K ≤ 14*K ∧ k-K ≤ (c-(B+2*K))/2 := by
  constructor <;> linarith

end AnchorCut
