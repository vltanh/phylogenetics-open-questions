module

public import DisplayedAssignment

open scoped Classical

public section

namespace DisplayedAssignmentChallenge

open DisplayedAssignment Filter Topology Finset MeasureTheory ProbabilityTheory

theorem optimum_exists {B : Type} [Fintype B] (fixed : ℝ) (loss : B → Bool → ℝ) :
    (∃ z, score fixed loss z = optimalScore fixed loss) ∧
      ∀ z, optimalScore fixed loss ≤ score fixed loss z := by
  exact DisplayedAssignment.optimum_exists fixed loss

theorem all_optima_are_products {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (z : B → Bool) :
    score fixed loss z = optimalScore fixed loss ↔
      ∀ b, loss b (z b) = min (loss b false) (loss b true) := by
  exact DisplayedAssignment.all_optima_are_products fixed loss z

theorem forcing_one_choice {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (b : B) (x : Bool) :
    (∃ z, z b = x ∧ score fixed loss z = optimalScore fixed loss + forcingCost loss b x) ∧
      ∀ z, z b = x → optimalScore fixed loss + forcingCost loss b x ≤ score fixed loss z := by
  exact DisplayedAssignment.forcing_one_choice fixed loss b x

theorem intersection_union_size {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A C : Set Ω) (α : ENNReal)
    (h : μ A ≤ α ∨ μ C ≤ α) : μ (A ∩ C) ≤ α := by
  exact DisplayedAssignment.intersection_union_size μ A C α h

theorem single_switch {B S : Type} (r : (B → Bool) → S)
    (stable : S → Prop) (localEdge : B → Bool → S → Prop)
    (hw : ∀ z t, r z = t ↔ stable t ∨ ∃ b, localEdge b (z b) t) :
    ∃ a : Profile B S, ∀ z, r z = resolution a z := by
  exact DisplayedAssignment.single_switch r stable localEdge hw

theorem marker_sum {B S Q : Type} [Fintype B] [Fintype Q] [DecidableEq B]
    (a : Q → Profile B S) (loss : Q → S → ℝ) (z : B → Bool) :
    ∑ q, loss q (resolution (a q) z) =
      score (∑ q, fixedCost (a q) (loss q)) (fun b x => ∑ q, gateCost (a q) (loss q) b x) z := by
  exact DisplayedAssignment.marker_sum a loss z

theorem local_regret {Q Z : Type} [Fintype Q] (exactLoss approxLoss : Q → Z → ℝ)
    (ε : Q → ℝ) (herror : ∀ q z, |approxLoss q z - exactLoss q z| ≤ ε q)
    (z y : Z) (hmin : ∑ q, approxLoss q z ≤ ∑ q, approxLoss q y) :
    ∑ q, exactLoss q z ≤ ∑ q, exactLoss q y + 2 * ∑ q, ε q := by
  exact DisplayedAssignment.local_regret exactLoss approxLoss ε herror z y hmin

theorem global_exists {I D : Type} [Fintype I] [Fintype D] [Nonempty D]
    {H : D → Type} [∀ d, Fintype (H d)] [∀ d, Nonempty (H d)]
    (fit : I → (d : D) → H d → ℝ) : ∃ d, ∃ s : I → H d, GlobalBest fit d s := by
  exact DisplayedAssignment.global_exists fit

theorem global_iff {I D : Type} [Fintype I] {H : D → Type} [∀ d, Fintype (H d)]
    [∀ d, Nonempty (H d)] (fit : I → (d : D) → H d → ℝ) (d : D) (s : I → H d) :
    GlobalBest fit d s ↔ (∀ e, orientationFit fit e ≤ orientationFit fit d) ∧
        ∀ i, fit i d (s i) = locusFit fit i d := by
  exact DisplayedAssignment.global_iff fit d s

theorem ordered_mass {A : Type} [Fintype A] [Nonempty A] (n : ℕ)
    (row : Fin n → (Fin n → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u v, (∀ j, j < i → u j = v j) → row i u = row i v) :
    ∑ u, ∏ i, row i u (u i) = 1 := by
  exact DisplayedAssignment.ordered_mass n row ht hc

theorem alignment_total {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
    (v n : ℕ) (row : Fin v → (Fin v → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u w, (∀ j, j < i → u j = w j) → row i u = row i w)
    (report : (Fin v → A) → Ω) :
    ∑ x : Fin n → Ω, alignment (fun t u => report u = x t)
      (fun u i => row i u (u i)) = 1 := by
  exact DisplayedAssignment.alignment_total v n row ht hc report

theorem positive_grid {A : Type} [Fintype A] [Nonempty A] (m : ℕ)
    (hm : Fintype.card A < m) (p : A → ℝ) (hn : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    ∃ q, gridRow m q ∧ ∀ a, ((m - Fintype.card A : ℝ) / m) * p a ≤ q a := by
  exact DisplayedAssignment.positive_grid m hm p hn ht

theorem alignment_bound {I F U : Type} [Fintype I] [Fintype F] [Fintype U]
    (allowed : I → U → Prop) (p q : U → F → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ u f, 0 ≤ p u f) (hq : ∀ u f, r * p u f ≤ q u f) :
    r ^ (Fintype.card F * Fintype.card I) * alignment allowed p ≤ alignment allowed q := by
  exact DisplayedAssignment.alignment_bound allowed p q r hr hp hq

theorem alignment_grid {I F U R A : Type} [Fintype I] [Fintype F] [Fintype U]
    [Fintype A] [Nonempty A] (m : ℕ) (hm : Fintype.card A < m)
    (allowed : I → U → Prop) (row : U → F → R) (state : U → F → A)
    (p : R → A → ℝ) (hn : ∀ j a, 0 ≤ p j a) (ht : ∀ j, ∑ a, p j a = 1) :
    ∃ q : R → A → ℝ, (∀ j, gridRow m (q j)) ∧
      ((m - Fintype.card A : ℝ) / m) ^ (Fintype.card F * Fintype.card I) *
        alignment allowed (fun u f => p (row u f) (state u f)) ≤
          alignment allowed (fun u f => q (row u f) (state u f)) := by
  exact DisplayedAssignment.alignment_grid m hm allowed row state p hn ht

theorem profile_gap (r best target : ℝ) (n : ℕ) (hr : 0 < r) (ht : 0 < target)
    (h : r ^ n * target ≤ best) :
    Real.log target - Real.log best ≤ -(n : ℝ) * Real.log r := by
  exact DisplayedAssignment.profile_gap r best target n hr ht h

theorem fit_size {Ω H : Type} [Fintype Ω] [Fintype H]
    (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x) (ht : ∀ e, ∑ x, P e x = 1)
    (p : Ω → ℝ) (c ρ : ℝ) (hc : 0 ≤ c) (h : H) (hproxy : ∀ x, ρ * p x ≤ P h x)
    (reject : Ω → Prop) (hr : ∀ x, reject x → ¬ kept P c h x) :
    c * ρ * chance p reject ≤ Fintype.card H := by
  exact DisplayedAssignment.fit_size P hn ht p c ρ hc h hproxy reject hr

theorem simultaneous {I Ω : Type} [Fintype I] [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (bad : I → Ω → Prop) (error : Ω → Prop)
    (he : ∀ x, error x → ∃ i, bad i x) (α : I → ℝ) (hs : ∀ i, chance p (bad i) ≤ α i) :
    chance p error ≤ ∑ i, α i := by
  exact DisplayedAssignment.simultaneous p hp bad error he α hs

theorem fit_power {Ω H : Type} [Fintype Ω]
    (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x) (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ) (h : H) (hproxy : ∀ x, ρ * p x ≤ P h x)
    (bad : Finset H) (miss : Ω → Prop) (hm : ∀ x, miss x → ∃ e ∈ bad, kept P c e x) :
    chance p miss ≤ Real.sqrt (c / ρ) * ∑ e ∈ bad, affinity p (P e) := by
  exact DisplayedAssignment.fit_power P hn p hp c ρ hc hρ h hproxy bad miss hm

theorem best_kept {H Ω : Type} (P : H → Ω → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (x : Ω) (h : H) (hp : 0 ≤ P h x) (hb : ∀ e, P e x ≤ P h x) :
    kept P c h x := by
  exact DisplayedAssignment.best_kept P c hc x h hp hb

theorem columns_total {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (ht : ∑ x, p x = 1)
    (n : ℕ) : ∑ x, columns p n x = 1 := by
  exact DisplayedAssignment.columns_total p ht n

theorem affinity_columns {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (n : ℕ) :
    affinity (columns p n) (columns q n) = affinity p q ^ n := by
  exact DisplayedAssignment.affinity_columns p q hp hq n

theorem affinity_strict {Ω : Type} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ht : ∑ x, p x = 1) (hu : ∑ x, q x = 1) (hne : p ≠ q) :
    affinity p q < 1 := by
  exact DisplayedAssignment.affinity_strict p q hp hq ht hu hne

theorem recovery_bound {Ω H : Type} [Fintype Ω] (P : H → Ω → ℝ) (hn : ∀ e x, 0 ≤ P e x)
    (c : ℝ) (hc : 0 ≤ c) (h : H) (bad : Finset H) (n : ℕ)
    (miss : (Fin n → Ω) → Prop)
    (hm : ∀ x, miss x → ∃ e ∈ bad, kept (fun j => columns (P j) n) c e x) :
    chance (columns (P h) n) miss ≤ Real.sqrt c * ∑ e ∈ bad, affinity (P h) (P e) ^ n := by
  exact DisplayedAssignment.recovery_bound P hn c hc h bad n miss hm

theorem recovery_limit {Ω H : Type} [Fintype Ω] (P : H → Ω → ℝ)
    (hn : ∀ e x, 0 ≤ P e x) (ht : ∀ e, ∑ x, P e x = 1) (c : ℝ) (hc : 0 ≤ c)
    (h : H) (bad : Finset H) (hsep : ∀ e ∈ bad, P h ≠ P e)
    (miss : (n : ℕ) → (Fin n → Ω) → Prop)
    (hm : ∀ n x, miss n x → ∃ e ∈ bad, kept (fun j => columns (P j) n) c e x) :
    Tendsto (fun n => chance (columns (P h) n) (miss n)) atTop (𝓝 0) := by
  exact DisplayedAssignment.recovery_limit P hn ht c hc h bad hsep miss hm

theorem gains (p residual : Bool → ℝ) (ht : p false + p true = 1) :
    guideProbability p residual none =
      (1 - p false * (1 - residual false) - p true * (1 - residual true)) / 3 ∧
    ∀ b, guideProbability p residual (some b) =
      guideProbability p residual none + p b * (1 - residual b) := by
  exact DisplayedAssignment.gains p residual ht

theorem fair_control (m : ℕ) (p q α : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (ha : α ∈ Set.Icc 0 1) :
    (∑ j ∈ range (m + 1), if fairTail m j ≤ α then binProbability m p q j else 0)
      ≤ α * (p + q) ^ m := by
  exact DisplayedAssignment.fair_control m p q α hp hpq ha

theorem triple_size (n : ℕ) (p q r α : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hr : 0 ≤ r)
    (ht : p + q + r = 1) (ha : α ∈ Set.Icc 0 1) :
    tripleTailRisk n p q r α ≤ α := by
  exact DisplayedAssignment.triple_size n p q r α hp hpq hr ht ha

theorem decision_floor {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) (d : Ω → Bool) :
    ∑ x, min (p x) (q x) ≤ decisionError p q d ∧
      ∃ b, decisionError p q b = ∑ x, min (p x) (q x) := by
  exact DisplayedAssignment.decision_floor p q d

theorem score_edits {n t : ℕ} (X Y : Fin n → ℝ)
    (hx : ∀ i, X i ∈ Set.Icc (-1 : ℝ) 1) (hy : ∀ i, Y i ∈ Set.Icc (-1 : ℝ) 1)
    (he : (univ.filter fun i => X i ≠ Y i).card ≤ t) :
    |(∑ i, Y i) - ∑ i, X i| ≤ 2*t := by
  exact DisplayedAssignment.score_edits X Y hx hy he

theorem robust_guides {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Bool → Fin n → Ω → ℝ) (hx : ∀ b i, Measurable (X b i))
    (hi : ∀ b, iIndepFun (X b) μ) (hr : ∀ b i ω, X b i ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Bool → ℝ) (hg : ∀ b i, (∫ ω, X b i ω ∂μ) = g b)
    (t : ℕ) (Y : Bool → Ω → ℝ) (hy : ∀ b ω, |Y b ω - ∑ i, X b i ω| ≤ 2*t)
    (d r : ℝ) (hd : 0 ≤ d) (hr' : 0 ≤ r) :
    ((∃ b, g b ≤ 0) →
      μ.real {ω | ∀ b, 2*t+d ≤ Y b ω} ≤ Real.exp (-d^2/(2*n))) ∧
    ((∀ b, 4*t+d+r ≤ n*g b) →
      μ.real {ω | ¬∀ b, 2*t+d ≤ Y b ω} ≤ 2 * Real.exp (-r^2/(2*n))) := by
  exact DisplayedAssignment.robust_guides hn μ X hx hi hr g hg t Y hy d r hd hr'

theorem varying_reports {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
    (v n : ℕ) (row : Fin v → (Fin v → A) → A → ℝ) (ht : ∀ i u, ∑ a, row i u a = 1)
    (hc : ∀ i u w, (∀ j, j < i → u j = w j) → row i u = row i w)
    (report : Fin n → (Fin v → A) → Ω) :
    ∑ x : Fin n → Ω, alignment (fun t u => report t u = x t)
      (fun u i => row i u (u i)) = 1 := by
  exact DisplayedAssignment.varying_reports v n row ht hc report

end DisplayedAssignmentChallenge
