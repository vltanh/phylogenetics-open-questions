module
public import AnchorCut.Results
public section
noncomputable section

namespace AnchorCutChallenge
open AnchorCut

theorem capacity_nonnegative (x : R → α) (e : Edge R α) (hd : metricCost e.d) :
    0 ≤ capacity e x := by
  exact AnchorCut.capacity_nonnegative x e hd

theorem snap_pair {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (a b : X) (B C : ℝ) (hc : 0 ≤ C) :
    B + (if f a = f b then 0 else C) ≤ B + (if a = b then 0 else C) := by
  exact AnchorCut.snap_pair f a b B C hc

theorem normalization [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (hd : ∀ i, metricCost (d i)) (he : ∀ e ∈ E, metricCost e.d)
    (rep : α → Fin p) (hr : ∀ j, s (rep (s j)) = s j) (fallback : Fin p)
    (A : Placement R p W) :
    ∃ f : R → Fin p, (∀ i, rep (s (f i)) = f i) ∧ score s x d E (canonical f) ≤ score s x d E A := by
  exact AnchorCut.normalization s x d E hd he rep hr fallback A

theorem canonical_score [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (hd : ∀ i, metricCost (d i)) (he : ∀ e ∈ E, metricCost e.d)
    (f : R → Fin p) : score s x d E (canonical f) = energy s x d E f := by
  exact AnchorCut.canonical_score s x d E hd he f

theorem binary_cut [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (a b : Fin p) (hab : a ≠ b) (side : R → Bool) :
    energy s x d E (fun i => if side i then a else b) =
      (E.map (fun e => base e x)).sum + network s x d E a b side := by
  exact AnchorCut.binary_cut s x d E a b hab side

theorem two_approximation (cost opt B : ℝ) (hB : 0 ≤ B) (rounding : cost ≤ 2*opt) :
    B + cost ≤ 2*(B+opt) := by
  exact AnchorCut.two_approximation cost opt B hB rounding

theorem isolating_normalization (G : Graph n) (T : Fin 3 → Fin n) (i : Fin 3)
    (X : Finset (Fin n)) (hi : T i ∈ X) (ho : ∀ j, j ≠ i → T j ∉ X)
    (minimum : ∀ Y : Finset (Fin n), T i ∈ Y → (∀ j, j ≠ i → T j ∉ Y) →
      boundary G X ≤ boundary G Y) (f : Fin n → Fin 3) (hf : feasible T f) :
    feasible T (fun v => if v ∈ X then i else f v) ∧
      cut G (fun v => if v ∈ X then i else f v) ≤ cut G f := by
  exact AnchorCut.isolating_normalization G T i X hi ho minimum f hf

theorem partition_boundaries (G : Graph n) (f : Fin n → Fin 3) :
    (∑ i : Fin 3, boundary G (Finset.univ.filter (fun v => f v = i))) = 2 * cut G f := by
  exact AnchorCut.partition_boundaries G f

theorem degree_sum (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3)
    (hw : feasible T f) (reduced : ∀ i (X : Finset (Fin n)), T i ∈ X →
      (∀ j, j ≠ i → T j ∉ X) → degree G (T i) ≤ boundary G X) :
    (∑ i, degree G (T i)) ≤ 2 * cut G f := by
  exact AnchorCut.degree_sum G T f hw reduced

theorem recolor_cost (G : Graph n) (f : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    cut G (Function.update f v a) ≤ cut G f + degree G v := by
  exact AnchorCut.recolor_cost G f v a

theorem pin_value (i z : Fin 3) :
    pin i z z = 2 + (if i = 0 then 0 else 1) + (if z = i then 0 else 1) ∧
      ∀ y : Fin 3, pin i z z ≤ pin i y z := by
  exact AnchorCut.pin_value i z

theorem graph_edge_value (a b : Fin 3) :
    (∀ y : Fin 3, 2*(if a = b then 0 else 1) ≤
      2*(if a = y then 0 else 1) + 2*(if b = y then 0 else 1)) ∧
    2*(if a = b then 0 else 1) = 2*(if a = a then 0 else 1) + 2*(if b = a then 0 else 1) := by
  exact AnchorCut.graph_edge_value a b

theorem auxiliary_minimum (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3) :
    (∃ l : HardRow G T → Fin 3, (∀ v, l (.inl v) = f v) ∧
      hardScore G T (canonical l) = (penalized G T f : ℝ)) ∧
    (∀ l : HardRow G T → Fin 3, (∀ v, l (.inl v) = f v) →
      (penalized G T f : ℝ) ≤ hardScore G T (canonical l)) := by
  exact AnchorCut.auxiliary_minimum G T f

theorem decoded (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T)
    (A : Placement (HardRow G T) 3 W) :
    ∃ f : Fin n → Fin 3, feasible T f ∧
      (terminalBase G T : ℝ) + 2 * (cut G f : ℝ) ≤ hardScore G T A := by
  exact AnchorCut.decoded G T hinj A

theorem hardness_identity (G : Graph n) (T : Fin 3 → Fin n) (hinj : Function.Injective T) :
    hardOpt G T = (terminalBase G T : ℝ) + 2 * (cutOpt G T : ℝ) := by
  exact AnchorCut.hardness_identity G T hinj

theorem reduction_constants (K B cap k c : ℝ) (hB : B ≤ 6*cap) (hcap : cap ≤ 2*K)
    (hdec : B+2*k ≤ c) : B+2*K ≤ 14*K ∧ k-K ≤ (c-(B+2*K))/2 := by
  exact AnchorCut.reduction_constants K B cap k c hB hcap hdec

end AnchorCutChallenge
