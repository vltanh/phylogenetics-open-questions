module

public import SplitTest

@[expose] public section

namespace SplitTestChallenge
open SplitTest Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

theorem scan_level {A T : Type} [Fintype A] {p : A → ℝ} {X : A → Table T} [Fintype T] (n : ℕ) (hn : 0 < n)
    (law : Law p)
    (b : Bounded X) (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X))
    {r : ℝ} (hr : 0 ≤ r) :
    chance (iid n p) (scan X r) ≤ 2 * (Fintype.card T : ℝ)^2 * tail n r := by
  exact SplitTest.scan_level n hn law b unit tie hr

theorem scan_miss {A T : Type} [Fintype A] {p : A → ℝ} {X : A → Table T} (n : ℕ) (hn : 0 < n)
    (law : Law p)
    (b : Bounded X) (unit : UnitTable (meanTable p X)) {i j k l : T} {δ : ℝ}
    (gap : Margin (meanTable p X) i j k l δ) {r u : ℝ} (hr : 0 ≤ r)
    (hu : 0 ≤ u) (big : 4 * (r+u) < δ) :
    chance (iid n p) (fun x => ¬scan X r x) ≤ 12 * tail n u := by
  exact SplitTest.scan_miss n hn law b unit gap hr hu big

theorem level_for {T A : Type} [Fintype T] [Fintype A] {p : A → ℝ} {X : A → Table T} {n : ℕ} {α : ℝ}
    [Nonempty T] (hn : 0 < n) (ha : 0 < α) (h : Law p) (b : Bounded X)
    (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X)) :
    chance (iid n p) (scan X (radius n (2 * (Fintype.card T : ℝ)^2) α)) ≤ α := by
  exact SplitTest.level_for hn ha h b unit tie

theorem power_for {T A : Type} [Fintype T] [Fintype A] {p : A → ℝ} {X : A → Table T} {n : ℕ} {α β δ : ℝ}
    (hn : 0 < n) (hb : 0 < β) (hd : 0 < δ) (h : Law p) (b : Bounded X)
    (unit : UnitTable (meanTable p X)) {i j k l : T} (gap : Margin (meanTable p X) i j k l δ)
    (enough : budget (Fintype.card T) δ α β ≤ n) :
    chance (iid n p) (fun x => ¬scan X (radius n (2 * (Fintype.card T : ℝ)^2) α) x) ≤ β := by
  exact SplitTest.power_for hn hb hd h b unit gap enough

theorem scaled_level {A T : Type} [Fintype A] {p : A → ℝ} {X : A → Table T} {n : ℕ} {s r : ℝ} [Fintype T]
    (hn : 0 < n) (law : Law p) (b : RangeScale X s)
    (unit : UnitTable (meanTable p X)) (tie : Ties (meanTable p X)) (hr : 0 ≤ r) :
    chance (iid n p) (scan X (s*r)) ≤ 2 * (Fintype.card T : ℝ)^2 * tail n r := by
  exact SplitTest.scaled_level hn law b unit tie hr

theorem scaled_miss {A T : Type} [Fintype A] {p : A → ℝ} {X : A → Table T} {n : ℕ} {s r u : ℝ}
    (hn : 0 < n) (law : Law p) (b : RangeScale X s)
    {i j k l : T} (dist : Four i j k l) (hu : 0 ≤ u)
    (hit : Separates (meanTable p X) (s*(r+u)) i j k l) :
    chance (iid n p) (fun x => ¬scan X (s*r) x) ≤ 12 * tail n u := by
  exact SplitTest.scaled_miss hn law b dist hu hit

theorem tree_ties {T I : Type} [Fintype I] {S : I → T → Bool} {q : I → ℝ} (h : Regular q)
    (tree : TreeCuts S q) : Ties (signal S q) := by
  exact SplitTest.tree_ties h tree

theorem signal_margin {T I : Type} [Fintype I] {S : I → T → Bool} {q : I → ℝ} {a b c d : T} {i j : I}
    (h : Regular q) (weak : WeakCuts S q)
    (dist : Four a b c d) (x : Groups (S i) a c b d) (y : Groups (S j) a d b c)
    (lo : q i < 1) (hi : q j < 1) {w ρ : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ ρ)
    (u : q i^2 + w ≤ 1) (v : q j^2 + w ≤ 1) (all : ∀ s t, ρ ≤ signal S q s t) :
    Margin (signal S q) a b c d (w * ρ^2) := by
  exact SplitTest.signal_margin h weak dist x y lo hi hw hp u v all

theorem ties_iff_tree {T I : Type} [Fintype I] {S : I → T → Bool} {q : I → ℝ} (h : Regular q)
    (weak : WeakCuts S q) (pos : ∀ i, 0 < q i) :
    Ties (signal S q) ↔ TreeCuts S q := by
  exact SplitTest.ties_iff_tree h weak pos

theorem mutation_law {G : Type} [Fintype G] [AddCommGroup G] {I : Type} [Fintype I] {q : I → ℝ}
    [DecidableEq I] (h : Regular q) : Law (mutations G q) := by
  exact SplitTest.mutation_law h

theorem scores_bounded {G : Type} [Fintype G] [AddCommGroup G] [Nontrivial G] {T I : Type} [Fintype I]
    (S : I → T → Bool) : Bounded (scores G S) := by
  exact SplitTest.scores_bounded S

theorem score_mean {T I : Type} [Fintype I] {q : I → ℝ} [DecidableEq I] (G : Type) [Fintype G]
    [AddCommGroup G] [Nontrivial G]
    (h : Regular q) (S : I → T → Bool) :
    meanTable (mutations G q) (scores G S) = signal S q := by
  exact SplitTest.score_mean G h S

theorem tree_level {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {S : I → T → Bool} {q : I → ℝ}
    {n : ℕ} {α : ℝ} (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G] [Nonempty T]
    (hn : 0 < n) (ha : 0 < α) (h : Regular q) (tree : TreeCuts S q) :
    chance (iid n (mutations G q))
      (scan (scores G S) (radius n (2 * (Fintype.card T : ℝ)^2) α)) ≤ α := by
  exact SplitTest.tree_level G hn ha h tree

theorem split_power {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {S : I → T → Bool} {q : I → ℝ}
    {n : ℕ} {α β : ℝ} (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G]
    (hn : 0 < n) (hb : 0 < β) (h : Regular q) (weak : WeakCuts S q)
    {a b c d : T} {i j : I} (dist : Four a b c d)
    (x : Groups (S i) a c b d) (y : Groups (S j) a d b c)
    {w ρ : ℝ} (hw : 0 < w) (hp : 0 < ρ) (u : q i^2 + w ≤ 1) (v : q j^2 + w ≤ 1)
    (low : ∀ s t, ρ ≤ signal S q s t)
    (enough : budget (Fintype.card T) (w * ρ^2) α β ≤ n) :
    chance (iid n (mutations G q))
      (fun x => ¬scan (scores G S) (radius n (2 * (Fintype.card T : ℝ)^2) α) x) ≤ β := by
  exact SplitTest.split_power G hn hb h weak dist x y hw hp u v low enough

theorem quartet_example {T A : Type} [Fintype T] [Fintype A] {p : A → ℝ} {X : A → Table T} {n : ℕ}
    (enough : 600 ≤ n) (card : Fintype.card T = 4)
    (law : Law p) (b : RangeScale X (2/3)) (unit : UnitTable (meanTable p X)) :
    (Ties (meanTable p X) → chance (iid n p) (scan X (1/10)) ≤ 1/20) ∧
    (∀ i j k l, ExampleMeans (meanTable p X) i j k l →
      chance (iid n p) (fun x => ¬scan X (1/10) x) ≤ 1/50) := by
  exact SplitTest.quartet_example enough card law b unit

theorem mixture_means (G : Type) [Fintype G] [AddCommGroup G]
    [Nontrivial G] : ExampleMeans (meanTable (mixture G) (mixtureScore G))
    (false,false) (true,true) (false,true) (true,false) := by
  exact SplitTest.mixture_means G

theorem dna_miss (G : Type) [Fintype G] [AddCommGroup G] [Nontrivial G] {n : ℕ}
    (four : Fintype.card G = 4) (enough : 600 ≤ n) :
    chance (iid n (mixture G)) (fun x => ¬scan (mixtureScore G) (1/10) x) ≤ 1/50 := by
  exact SplitTest.dna_miss G four enough

theorem corr_bounded {m : ℕ} : Bounded (corr (m:=m)) := by
  exact SplitTest.corr_bounded

theorem star_null (m : ℕ) :
    Law (SplitTest.star m) ∧ UnitTable (meanTable (SplitTest.star m) corr) ∧ Ties (meanTable (SplitTest.star m) corr) := by
  exact SplitTest.star_null m

theorem change_margin {t u : ℝ} {m : ℕ} (h : Sparse t u) (j : Fin m) :
    Law (change t u j) ∧ UnitTable (meanTable (change t u j) corr) ∧
    Margin (meanTable (change t u j) corr)
      (j,false,false) (j,true,true) (j,false,true) (j,true,false) (t/32) := by
  exact SplitTest.change_margin h j

theorem ratio_chi (t u : ℝ) :
    avg base (fun w => localRatio t u w ^ 2) = 1 + chi t u := by
  exact SplitTest.ratio_chi t u

theorem forward_bound {t u α β : ℝ} {m n : ℕ} {φ : (Fin n → Pattern m) → ℝ} (hm : 0 < m) (h : Sparse t u)
    (ha : α ≤ 1/2) (hb : β ≤ 1/2)
    (unit : admissible φ) (level : avg (iid n (SplitTest.star m)) φ ≤ α)
    (power : ∀ j : Fin m, 1-β ≤ avg (iid n (change t u j)) φ) :
    m * (1-α-β)^2 ≤ α * (1-α) * ((1 + chi t u)^n - 1) := by
  exact SplitTest.forward_bound hm h ha hb unit level power

theorem reverse_bound {t u α β : ℝ} {m n : ℕ} {φ : (Fin n → Pattern m) → ℝ} (j : Fin m) (h : Sparse t u)
    (ha : α ≤ 1/2)
    (hb : β ≤ 1/2) (pos : 0 < β) (unit : admissible φ)
    (level : avg (iid n (SplitTest.star m)) φ ≤ α)
    (power : 1-β ≤ avg (iid n (change t u j)) φ) :
    (1-α-β)^2 ≤ β * (1-β) * ((1 + 2 * chi t u)^n - 1) := by
  exact SplitTest.reverse_bound j h ha hb pos unit level power

theorem necessary {t u α β : ℝ} {m n : ℕ} {φ : (Fin n → Pattern m) → ℝ} (hm : 0 < m) (h : Sparse t u)
    (ha : 0 < α) (sa : α ≤ 1/2) (hb : 0 < β) (sb : β ≤ 1/2)
    (unit : admissible φ) (level : avg (iid n (SplitTest.star m)) φ ≤ α)
    (power : ∀ j : Fin m, 1-β ≤ avg (iid n (change t u j)) φ) :
    demand m t α β ≤ n := by
  exact SplitTest.necessary hm h ha sa hb sb unit level power

theorem binary_sufficient {m n : ℕ} {α β δ : ℝ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < α) (hb : 0 < β)
    (hd : 0 < δ) (enough : budget (4*m) δ α β ≤ n) :
    Works (binaryTest n m α) δ α β := by
  exact SplitTest.binary_sufficient hm hn ha hb hd enough

theorem binary_necessary {m n : ℕ} {α β δ : ℝ} (hm : 0 < m)
    (ha : 0 < α) (sa : α ≤ 1/2) (hb : 0 < β) (sb : β ≤ 1/2)
    (hd : 0 < δ) (sd : δ ≤ 1/128)
    {φ : (Fin n → Pattern m) → ℝ} (test : Works φ δ α β) :
    demand m (32*δ) α β ≤ n := by
  exact SplitTest.binary_necessary hm ha sa hb sb hd sd test

theorem saturation_probability {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ) {S : Finset ι} (hS : MaxCompatible E S) :
    (⨆ m : ℕ, μ (rejection E Z t (saturation S m))) = μ (outsideEvent Z t S) := by
  exact SplitTest.saturation_probability E μ Z t hS

theorem exact_null_envelope {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : ∀ ⦃x y⦄, E x y → E y x) (hirr : Irreflexive E) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S}, μ (outsideEvent Z t S.val) := by
  exact SplitTest.exact_null_envelope E μ Z t hsymm hirr

theorem independent_outside_probability {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    μ (outsideEvent Z t S) =
      1 - ∏ i ∈ (Finset.univ \ S), μ {ω | Z i ω ≤ t i} := by
  exact SplitTest.independent_outside_probability μ Z t S hZ hind

theorem independent_null_envelope {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : ∀ ⦃x y⦄, E x y → E y x) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S},
        (1 - ∏ i ∈ (Finset.univ \ S.val), μ {ω | Z i ω ≤ t i}) := by
  exact SplitTest.independent_null_envelope E μ Z t hsymm hirr hZ hind

theorem uniform_null_envelope_max {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : ∀ ⦃x y⦄, E x y → E y x) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) (hqone : q ≤ 1)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card ≤ k)
    (hatt : ∃ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  exact SplitTest.uniform_null_envelope_max E μ Z t hsymm hirr hZ hind q k hq hqone hcard hatt

theorem uniform_null_envelope {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : ∀ ⦃x y⦄, E x y → E y x) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  exact SplitTest.uniform_null_envelope E μ Z t hsymm hirr hZ hind q k hq hcard

theorem pair_power_lower_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → Prop)
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t θ : ι → ℝ)
    (hind : iIndepFun Z μ) (hirr : Irreflexive E) {i j : ι} (hij : E i j) :
    μ {ω | t i - θ i < Z i ω} * μ {ω | t j - θ j < Z j ω} ≤
      μ (rejection E Z t θ) := by
  exact SplitTest.pair_power_lower_bound E μ Z t θ hind hirr hij

theorem crossing_criterion (n : ℕ) (a b : ℕ × ℕ) (ha : internal n a) (hb : internal n b) :
    incompatible n a b ↔ (interlaces a b ∨ interlaces b a) := by
  exact SplitTest.crossing_criterion n a b ha hb

theorem diagonal_card {E : Type*} [Fintype E] (n : ℕ) (hn : 4 ≤ n)
    (D : E ↪ ℕ × ℕ) (hD : labels n D) : Fintype.card E = diagonalCount n := by
  exact SplitTest.diagonal_card n hn D hD

theorem maximal_complete {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ} {S : Finset E}
    (hn : 4 ≤ n) (hd : labels n D) :
    MaxCompatible (crosses D) S ↔ complete n D S := by
  exact SplitTest.maximal_complete hn hd

theorem excluded {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ} {S : Finset E}
    (hn : 4 ≤ n) (hd : labels n D) (hs : MaxCompatible (crosses D) S) :
    (univ \ S).card = (n-2)*(n-3)/2 := by
  exact SplitTest.excluded hn hd hs

theorem uniform_circle {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hn : 4 ≤ n) (hd : labels n D) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (t : E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) :
    (⨆ θ : {θ : E → ℝ // NullSignal (crosses D) θ},
      μ (rejection (crosses D) Z t θ.val)) = 1 - q ^ ((n-2)*(n-3)/2) := by
  exact SplitTest.uniform_circle hn hd μ Z t hZ hind q hq

theorem bellman_exact (q D : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hD : ∀ i j, 0 ≤ D i j)
    (hupper : BellmanUpper q D) (hattains : BellmanAttains q D)
    {i j : ℕ} (hij : i < j) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (D i j) := by
  exact SplitTest.bellman_exact q D hq hD hupper hattains hij

theorem finite_table {n i j : ℕ} {q B : ℕ → ℕ → ℝ} (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (ij : i < j) (inside : j < n) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (B i j) := by
  exact SplitTest.finite_table h pq pB ij inside

theorem optimal_retained {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ} {q B : ℕ → ℕ → ℝ}
    (hn : 4 ≤ n) (hd : labels n D)
    (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (outer : q 0 (n-1) = 1) :
    IsGreatest {w : ℝ | ∃ S, MaxCompatible (crosses D) S ∧ (∏ i ∈ S, factor D q i) = w}
      (B 0 (n-1)) := by
  exact SplitTest.optimal_retained hn hd h pq pB outer

theorem exact_circle {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hn : 4 ≤ n) (hd : labels n D) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (t : E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q B : ℕ → ℕ → ℝ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = ENNReal.ofReal (factor D q i))
    (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (outer : q 0 (n-1) = 1) :
    (⨆ θ : {θ : E → ℝ // NullSignal (crosses D) θ}, μ (rejection (crosses D) Z t θ.val)) =
      if ∃ i, factor D q i = 0 then 1
      else 1 - ENNReal.ofReal ((∏ i, factor D q i) / B 0 (n-1)) := by
  exact SplitTest.exact_circle hn hd μ Z t hZ hind q B hq h pq pB outer

end SplitTestChallenge
