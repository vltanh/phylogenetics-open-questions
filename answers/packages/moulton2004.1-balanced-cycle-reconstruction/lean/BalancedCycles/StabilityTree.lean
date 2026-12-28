import BalancedCycles.Main

/-! The sharp stability estimate for actual trees. All realizing-cover
hypotheses of `Stability.lean` are discharged by the recursive routing theorem.
The trees may have different topologies and different planar leaf orders. -/

namespace BalancedCycles

open scoped BigOperators

variable {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]

theorem tourArcs_length (w : List α) : (tourArcs w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a l => simp [tourArcs]

theorem coverArcs_length (C : Cover α) :
    (coverArcs C).length = C.flatten.length := by
  induction C with
  | nil => rfl
  | cons w C ih =>
      simpa only [coverArcs, List.flatMap_cons, List.flatten_cons,
        List.length_append, tourArcs_length] using
          congrArg (fun n => w.length + n) ih

private theorem tourArcs_endpoints (w : List α) {a : α × α}
    (ha : a ∈ tourArcs w) : a.1 ∈ w ∧ a.2 ∈ w := by
  cases w with
  | nil => simp [tourArcs] at ha
  | cons x l =>
      have hm := List.of_mem_zip ha
      refine ⟨hm.1, ?_⟩
      have hright : a.2 ∈ l ++ [x] := hm.2
      simpa [or_comm] using hright

theorem coverArcs_endpoints (L : List α) (C : Cover α) (hv : Covers L C)
    {a : α × α} (ha : a ∈ coverArcs C) : a.1 ∈ L ∧ a.2 ∈ L := by
  obtain ⟨w, hw, haw⟩ := List.mem_flatMap.mp ha
  have he := tourArcs_endpoints w haw
  exact ⟨hv.mem_iff.mp (List.mem_flatten.mpr ⟨w, hw, he.1⟩),
    hv.mem_iff.mp (List.mem_flatten.mpr ⟨w, hw, he.2⟩)⟩

private theorem countP_zero_false {β : Type*} (L : List β) (p : β → Bool)
    (h : L.countP p = 0) {a : β} (ha : a ∈ L) : p a = false := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
      cases hb : p b
      · have ht : L.countP p = 0 := by simpa [hb] using h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact ih ht ha
      · simp [hb] at h

theorem routed_arc_inactive (g : α → G) (t : Tree α) (ht : t.Good)
    (hg : t.charge g = 0) {a : α × α}
    (ha : a ∈ coverArcs (route g t).1) {e : List α × ℝ}
    (he : e ∈ t.edges) (hz : wordCharge g e.1 = 0) :
    separates e.1 a.1 a.2 = false := by
  have hzero : crossCount e.1 (route g t).1 = 0 := by
    simpa only [hz, if_true] using (route_realizes g t ht hg).2.2 e he
  exact countP_zero_false _ _ hzero ha

private theorem product_nonnegative {β : Type*} (L : List β) (f : β → ℝ)
    (hf : ∀ e ∈ L, 0 ≤ f e) : 0 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons e L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (hf e (by simp))
        (ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)))

private theorem product_mono {β : Type*} (L : List β) (f h : β → ℝ)
    (hf : ∀ e ∈ L, 0 ≤ f e) (hfh : ∀ e ∈ L, f e ≤ h e) :
    (L.map f).prod ≤ (L.map h).prod := by
  induction L with
  | nil => simp
  | cons e L ih =>
      have hfL := fun a ha => hf a (List.mem_cons_of_mem _ ha)
      have hfhL := fun a ha => hfh a (List.mem_cons_of_mem _ ha)
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (hfh e (by simp)) (ih hfL hfhL)
        (product_nonnegative L f hfL) ((hf e (by simp)).trans (hfh e (by simp)))

/-- Every pair factor in the constructed optimizer dominates the whole flow.
This structural fact is why square-root reconstruction is actually Lipschitz
on the tree-model locus, even at zero correlations. -/
theorem flow_le_routed_pair (g : α → G) (t : Tree α) (ht : t.Good)
    (hw : t.UnitWeights) (hg : t.charge g = 0) {a : α × α}
    (ha : a ∈ coverArcs (route g t).1) :
    flow g t.edges ≤ pairCorr t.edges a.1 a.2 := by
  apply product_mono
  · intro e he
    by_cases hz : wordCharge g e.1 = 0 <;> simp [hz, (hw e he).1]
  · intro e he
    by_cases hz : wordCharge g e.1 = 0
    · simp [hz, routed_arc_inactive g t ht hg ha he hz]
    · cases hsep : separates e.1 a.1 a.2 <;> simp [hz, hsep, (hw e he).2]

private theorem fin_product_list {β : Type*} (L : List β) (f : β → ℝ) :
    (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
  rw [← List.prod_ofFn, List.ofFn_comp', List.ofFn_get]

theorem tree_stability_one_sided (g : α → G) (t u : Tree α)
    (ht : t.Good) (hu : u.Good) (hwt : t.UnitWeights) (hwu : u.UnitWeights)
    (hg : t.charge g = 0) (hp : t.leaves.Perm u.leaves)
    (hn : 2 ≤ t.leaves.length) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves,
      |pairCorr t.edges x y - pairCorr u.edges x y| ≤ δ) :
    flow g t.edges - flow g u.edges ≤ (t.leaves.length : ℝ) / 2 * δ := by
  let C := (route g t).1
  let A := coverArcs C
  let a : Fin A.length → ℝ := fun i => pairCorr t.edges (A.get i).1 (A.get i).2
  let b : Fin A.length → ℝ := fun i => pairCorr u.edges (A.get i).1 (A.get i).2
  have hC : Balanced g C ∧ Covers t.leaves C :=
    ⟨(route_realizes g t ht hg).1, (route_realizes g t ht hg).2.1⟩
  have hlen : A.length = t.leaves.length :=
    (coverArcs_length C).trans hC.2.length_eq
  have hsize : 2 ≤ (Finset.univ : Finset (Fin A.length)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, hlen] using hn
  have hprodA : (∏ i : Fin A.length, a i) = (flow g t.edges) ^ 2 := by
    change (∏ i : Fin A.length, pairCorr t.edges (A.get i).1 (A.get i).2) = _
    rw [fin_product_list A (fun p => pairCorr t.edges p.1 p.2)]
    exact routed_score g t ht hg
  have hprodB : (∏ i : Fin A.length, b i) ≤ (flow g u.edges) ^ 2 := by
    change (∏ i : Fin A.length, pairCorr u.edges (A.get i).1 (A.get i).2) ≤ _
    rw [fin_product_list A (fun p => pairCorr u.edges p.1 p.2)]
    exact score_le_flow_sq g u hu hwu C hC.1 (hC.2.trans hp)
  have hdom : ∀ i ∈ (Finset.univ : Finset (Fin A.length)), flow g t.edges ≤ a i := by
    intro i _
    exact flow_le_routed_pair g t ht hwt hg (List.get_mem A i)
  have hpert : ∀ i ∈ (Finset.univ : Finset (Fin A.length)), a i - δ ≤ b i := by
    intro i _
    have he := coverArcs_endpoints t.leaves C hC.2 (List.get_mem A i)
    have h := (abs_le.mp (hclose _ he.1 _ he.2)).2
    dsimp only [a, b]
    linarith
  have h := realizing_cover_stability_one_sided Finset.univ a b
    (flow g t.edges) (flow g u.edges) δ hsize
    (flow_nonneg g t hwt) (flow_nonneg g u hwu) hδ hdom hpert hprodA hprodB
  simpa only [Finset.card_univ, Fintype.card_fin, hlen] using h

/-- Uniform sharp stability across different tree topologies, for all weights
in [0,1], including disconnected boundary points. No optimizer premise remains. -/
theorem tree_stability (g : α → G) (t u : Tree α)
    (ht : t.Good) (hu : u.Good) (hwt : t.UnitWeights) (hwu : u.UnitWeights)
    (hg : t.charge g = 0) (hp : t.leaves.Perm u.leaves)
    (hn : 2 ≤ t.leaves.length) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves,
      |pairCorr t.edges x y - pairCorr u.edges x y| ≤ δ) :
    |flow g t.edges - flow g u.edges| ≤ (t.leaves.length : ℝ) / 2 * δ := by
  have hgu : u.charge g = 0 := by
    have he : t.charge g = u.charge g := (hp.map g).sum_eq
    exact he.symm.trans hg
  have hnu : 2 ≤ u.leaves.length := by simpa only [hp.length_eq] using hn
  have hreverse : ∀ x ∈ u.leaves, ∀ y ∈ u.leaves,
      |pairCorr u.edges x y - pairCorr t.edges x y| ≤ δ := by
    intro x hx y hy
    simpa only [abs_sub_comm] using
      hclose x (hp.mem_iff.mpr hx) y (hp.mem_iff.mpr hy)
  have hf := tree_stability_one_sided g t u ht hu hwt hwu hg hp hn δ hδ hclose
  have hb := tree_stability_one_sided g u t hu ht hwu hwt hgu hp.symm hnu δ hδ hreverse
  rw [← hp.length_eq] at hb
  exact abs_le.mpr ⟨by linarith, hf⟩

end BalancedCycles
