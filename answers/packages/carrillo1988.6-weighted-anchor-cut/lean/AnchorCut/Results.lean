module
public import AnchorCut.RawScores
public import AnchorCut.CutBounds
public import AnchorCut.HardBridge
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
  · have hg : ∀ j, s (g (A.anchor j)) = s j := by
      intro j
      dsimp only [g]
      split
      next h =>
        have hj : Classical.choose h = j := A.anchor.injective (Classical.choose_spec h)
        simpa only [hj] using hr j
      next h => exact (h ⟨j,rfl⟩).elim
    unfold score
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i _
      exact anchorRaw_mapped_le s x A i (d i) (hd i) g hg
    · apply List.sum_le_sum
      intro e hee
      exact pairRaw_mapped_le x A e.u e.v e.d (he e hee) g

theorem canonical_score [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (hd : ∀ i, metricCost (d i)) (he : ∀ e ∈ E, metricCost e.d)
    (f : R → Fin p) : score s x d E (canonical f) = energy s x d E f := by
  classical
  unfold score energy
  apply congrArg₂ (fun a b : ℝ => a+b)
  · apply Finset.sum_congr rfl
    intro i _
    rw [anchorRaw_canonical _ _ _ _ _ ((hd i).2.2.1 none),unary_eq]
  · congr 1
    apply List.map_congr_left
    intro e hee
    rw [pairRaw_eq _ _ _ _ _ ((he e hee).2.2.1 none)]
    by_cases hf : f e.u = f e.v <;> simp [canonical,base,capacity,hf]

theorem binary_cut [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (a b : Fin p) (hab : a ≠ b) (side : R → Bool) :
    energy s x d E (fun i => if side i then a else b) =
      (E.map (fun e => base e x)).sum + network s x d E a b side := by
  classical
  induction E with
  | nil =>
    simp only [energy,network,List.map_nil,List.sum_nil,add_zero,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    cases side i <;> simp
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
  · classical
    have hm := minimum (X.filter (fun v => f v = i)) (by simp [hi,hf i]) (by
      intro j hji
      simp [ho j hji])
    have hb := isolating_cut_bound G f X i
    omega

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
      (try split_ifs at *) <;> simp_all <;> omega

lemma penalized_update_le (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T)
    (f : Fin n → Fin 3) (i : Fin 3) :
    penalized G T (Function.update f (T i) i) ≤ penalized G T f := by
  classical
  by_cases hi : f (T i) = i
  · have hu : Function.update f (T i) i = f := by
      funext v
      by_cases hv : v = T i <;> simp [Function.update,hv,hi]
    simp [hu]
  · have hc := recolor_cost G f (T i) i
    fin_cases i <;>
      simp [penalized,Fin.sum_univ_three,Function.update,hinj.eq_iff] at hc ⊢ <;>
      split_ifs at * <;> simp_all <;> omega

lemma repair_terminals (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T)
    (f : Fin n → Fin 3) :
    ∃ g, feasible T g ∧ penalized G T g ≤ penalized G T f := by
  classical
  let f0 := Function.update f (T 0) 0
  let f1 := Function.update f0 (T 1) 1
  let f2 := Function.update f1 (T 2) 2
  refine ⟨f2,?_,(penalized_update_le G T hinj f1 2).trans
    ((penalized_update_le G T hinj f0 1).trans (penalized_update_le G T hinj f 0))⟩
  intro i
  fin_cases i <;> simp [f2,f1,f0,Function.update,hinj.eq_iff]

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
  classical
  let l : HardRow G T → Fin 3
    | .inl v => f v
    | .inr (.inl j) => f (G.get j).1
    | .inr (.inr a) => f (T a.1)
  constructor
  · refine ⟨l,fun _ => rfl,?_⟩
    rw [hardScore_cast]
    apply congrArg Nat.cast
    rw [← penalized_parts]
    unfold gadgetCost
    apply congrArg₂ Nat.add
    · apply Finset.sum_congr rfl
      intro j _
      simp [l,eq_comm]
    · apply Finset.sum_congr rfl
      intro a _
      exact (pin_value a.1 (f (T a.1))).1
  · intro l hl
    rw [hardScore_cast]
    apply Nat.cast_le.mpr
    rw [← penalized_parts]
    unfold gadgetCost
    apply add_le_add
    · apply Finset.sum_le_sum
      intro j _
      simpa only [hl] using
        (graph_edge_value (f (G.get j).1) (f (G.get j).2)).1 (l (.inr (.inl j)))
    · apply Finset.sum_le_sum
      intro a _
      have h := (pin_value a.1 (f (T a.1))).2 (l (.inr (.inr a)))
      rw [(pin_value a.1 (f (T a.1))).1] at h
      simpa only [hl] using h

theorem decoded (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T)
    (A : Placement (HardRow G T) 3 W) :
    ∃ f : Fin n → Fin 3, feasible T f ∧
      (terminalBase G T : ℝ) + 2 * (cut G f : ℝ) ≤ hardScore G T A := by
  classical
  obtain ⟨l,_,hs⟩ := normalization id (hardLetter G T) (hardAnchorPrice G T)
    (hardEdges G T) (hardAnchorPrice_metric G T) (hardEdges_metric G T) id (fun _ => rfl) 0 A
  have hnorm : hardScore G T (canonical l) ≤ hardScore G T A := by
    simpa only [← hardScore_as_score] using hs
  let old : Fin n → Fin 3 := fun v => l (.inl v)
  have hlo := (auxiliary_minimum G T old).2 l (fun _ => rfl)
  obtain ⟨f,hf,hp⟩ := repair_terminals G T hinj old
  change ∀ i, f (T i) = i at hf
  refine ⟨f,hf,?_⟩
  have heq : penalized G T f = terminalBase G T + 2 * cut G f := by
    simp [penalized,hf]
  have hreal : (terminalBase G T : ℝ) + 2 * (cut G f : ℝ) ≤ (penalized G T old : ℝ) := by
    exact_mod_cast (show terminalBase G T + 2 * cut G f ≤ penalized G T old by simpa [heq] using hp)
  exact hreal.trans (hlo.trans hnorm)

theorem hardness_identity (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T) :
    hardOpt G T = (terminalBase G T : ℝ) + 2 * (cutOpt G T : ℝ) := by
  classical
  let initial : Fin n → Fin 3 := fun v => if h : ∃ i, T i = v then Classical.choose h else 0
  have hi : feasible T initial := by
    intro i
    dsimp only [initial]
    split
    next h => exact hinj (Classical.choose_spec h)
    next h => exact (h ⟨i,rfl⟩).elim
  have nonempty : {k | ∃ f, feasible T f ∧ cut G f = k}.Nonempty :=
    ⟨cut G initial,initial,hi,rfl⟩
  obtain ⟨f,hf,hopt⟩ := Nat.sInf_mem nonempty
  change ∀ i, f (T i) = i at hf
  change cut G f = cutOpt G T at hopt
  obtain ⟨l,_,hl⟩ := (auxiliary_minimum G T f).1
  have hpen : penalized G T f = terminalBase G T + 2 * cutOpt G T := by
    simp [penalized,hf,hopt]
  let value : ℝ := (terminalBase G T : ℝ) + 2 * (cutOpt G T : ℝ)
  have attained : value ∈ {z | ∃ (W : Nat) (A : Placement (HardRow G T) 3 W), hardScore G T A = z} := by
    refine ⟨3,canonical l,?_⟩
    rw [hl,hpen]
    simp [value]
  have lower : ∀ z ∈ {z | ∃ (W : Nat) (A : Placement (HardRow G T) 3 W), hardScore G T A = z}, value ≤ z := by
    rintro z ⟨W,A,rfl⟩
    obtain ⟨g,hg,hh⟩ := decoded G T hinj A
    have ho : cutOpt G T ≤ cut G g := Nat.sInf_le ⟨g,hg,rfl⟩
    have hor : (cutOpt G T : ℝ) ≤ (cut G g : ℝ) := Nat.cast_le.mpr ho
    exact (by dsimp [value]; linarith : value ≤ (terminalBase G T : ℝ) + 2 * (cut G g : ℝ)).trans hh
  unfold hardOpt
  exact le_antisymm (csInf_le ⟨value,lower⟩ attained) (le_csInf ⟨value,attained⟩ lower)

theorem reduction_constants (K B cap k c : ℝ) (hB : B ≤ 6*cap) (hcap : cap ≤ 2*K)
    (hdec : B+2*k ≤ c) : B+2*K ≤ 14*K ∧ k-K ≤ (c-(B+2*K))/2 := by
  constructor <;> linarith

end AnchorCut
