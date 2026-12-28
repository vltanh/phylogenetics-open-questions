module

public import ThreeBlob.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ThreeBlobChallenge
open ThreeBlob ThreeBlob.Network
open Finset Filter Topology MeasureTheory
open scoped Classical

theorem concrete_binary_network : BinaryDAGCertificate := by
  exact ThreeBlob.concrete_binary_network

theorem concrete_three_blob : ThreeBlobCertificate := by
  exact ThreeBlob.concrete_three_blob

theorem actual_switching_edges (z : Bool) :
    (switchingTree z).edges = switchingEdges z := by
  exact ThreeBlob.actual_switching_edges z

theorem switching_reduction (z : Bool) : (switchingTree z).reduce = commonTree := by
  exact ThreeBlob.switching_reduction z

theorem grafted_switching {α : Type*} (f : Sample → ThreeBlob.Tree α) (z : Bool) :
    (switchingTree z).reduce.graft f = commonTree.graft f := by
  exact ThreeBlob.grafted_switching f z

theorem triangle_law_eq_atom {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) : triangleLaw g f = atomLaw (commonTree.graft f) := by
  exact ThreeBlob.triangle_law_eq_atom g f

theorem mixture_contraction {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (g : ι → ℝ) (f : ι → Sample → ThreeBlob.Tree α) :
    mixture w (fun i => triangleLaw (g i) (f i)) =
      mixture w (fun i => atomLaw (commonTree.graft (f i))) := by
  exact ThreeBlob.mixture_contraction w g f

theorem no_topological_detector {α : Type*} [DecidableEq α] (g : ℝ)
    (f : Sample → ThreeBlob.Tree α) :
    ¬ ∃ detector : (ThreeBlob.Tree α → ℝ) → Bool,
      detector (atomLaw (commonTree.graft f)) = false ∧
      detector (triangleLaw g f) = true := by
  exact ThreeBlob.no_topological_detector g f

theorem three_port_cut_enumeration :
    ∀ S : Finset Port, S.Nonempty → S ≠ Finset.univ → portCut S ∈ tripodCuts := by
  exact ThreeBlob.three_port_cut_enumeration

theorem three_port_cut_absorption (C : Finset PortCut) (hC : ProperLocalCuts C) :
    tripodCuts ∪ C = tripodCuts := by
  exact ThreeBlob.three_port_cut_absorption C hC

theorem lifted_three_port_absorption {β : Type*} [DecidableEq β] (lift : PortCut → β)
    (C : Finset PortCut) (hC : ProperLocalCuts C) :
    (tripodCuts ∪ C).image lift = tripodCuts.image lift := by
  exact ThreeBlob.lifted_three_port_absorption lift C hC

theorem fork_exists {V E : Type*}
    [Fintype V] (N : Network V E) : ∃ v i j, N.Fork v i j := by
  exact ThreeBlob.Network.fork_exists N

theorem closed_of_dominates {V E : Type*} {N : Network V E} {v : V}
    [Fintype V] (hd : ∀ i, N.Reach v (N.tip i) →
    ∀ s, N.Under s v (N.tip i)) : N.Closed v := by
  exact ThreeBlob.Network.closed_of_dominates hd

theorem star_iff {V E : Type*}
    [Fintype V] (N : Network V E) :
    N.Star ↔ ∃ v i j, N.Fork v i j ∧
      ∀ e, N.head e = v ∨ N.tail e = v → N.Bridge e := by
  exact ThreeBlob.Network.star_iff N

theorem move_of_not_star {V E : Type*} {N : Network V E}
    [Fintype V] (hn : ¬ N.Star) :
    ∃ e i j, N.TreeArc e ∧ N.Moves e i j := by
  exact ThreeBlob.Network.move_of_not_star hn

theorem arm_disjoint {V E : Type*} {N : Network V E} {i j : Port} {s : V → Bool}
    {e : E} (hne : i ≠ j) (hi : N.arm s i e) : ¬ N.arm s j e := by
  exact ThreeBlob.Network.arm_disjoint hne hi

theorem locality {V E : Type*} {N : Network V E}
    (hstar : N.Star) :
    ∃ χ : V → Port, ∀ a s t, (∀ w, χ w = a → s w = t w) →
      ∀ e, N.arm s a e ↔ N.arm t a e := by
  exact ThreeBlob.Network.locality hstar

theorem recombine {V E : Type*} {N : Network V E}
    (hstar : N.Star) (q : Port → V → Bool) :
    ∃ s, ∀ i e, N.arm s i e ↔ N.arm (q i) i e := by
  exact ThreeBlob.Network.recombine hstar q

theorem no_movement {V E : Type*} {N : Network V E} {i j : Port} {e : E}
    (hs : N.Star) : ¬N.Moves e i j := by
  exact ThreeBlob.Network.no_movement hs

theorem star_of_unique_parents {V E : Type*}
    [Fintype V] (N : Network V E)
    (hp : ∀ x b c, N.pick x b = N.pick x c) : N.Star := by
  exact ThreeBlob.Network.star_of_unique_parents N hp

theorem triangle_moves : triangle.Moves 2 1 2 := by
  exact ThreeBlob.triangle_moves

theorem distinct_status : ¬ triangle.Star ∧ starTree.Star := by
  exact ThreeBlob.distinct_status

theorem core_edges (s : Node → Bool) (t : StarNode → Bool) :
    chosenEdges triangle s = (rawTriangle (s 3)).edges ∧
      chosenEdges starTree t = rawStar.edges := by
  exact ThreeBlob.core_edges s t

theorem core_collapse {α : Type*} (f : Port → ThreeBlob.Tree α) (z : Bool) :
    (rawTriangle z).reduce.graft f = rawStar.reduce.graft f := by
  exact ThreeBlob.core_collapse f z

theorem all_quartets {α : Type*} [DecidableEq α] (g : ℝ) (f : Port → ThreeBlob.Tree α) :
    displayedCF g f = quartetCF (rawStar.reduce.graft f) := by
  exact ThreeBlob.all_quartets g f

theorem no_cf_detector {α : Type*} [DecidableEq α] (g : ℝ) (f : Port → ThreeBlob.Tree α) :
    ¬∃ d : (α → α → α → α → ℝ) → Bool,
      (d (displayedCF g f) = true ↔ triangle.Star) ∧
      (d (quartetCF (rawStar.reduce.graft f)) = true ↔ starTree.Star) := by
  exact ThreeBlob.no_cf_detector g f

theorem tripod_arm_recovery (a b c : ℝ) :
    tripodArms (a + b) (a + c) (b + c) = (a,b,c) := by
  exact ThreeBlob.tripod_arm_recovery a b c

theorem distance_eq {V E : Type*} {i j : Port}
    [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool)
    (hne : i ≠ j) :
    N.Distance l s i j = N.Length l s i + N.Length l s j := by
  exact ThreeBlob.Network.distance_eq N l s hne

theorem distance_recovery {V E : Type*}
    [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool) :
    tripodArms (N.Distance l s 0 1) (N.Distance l s 0 2) (N.Distance l s 1 2) =
      (N.Length l s 0, N.Length l s 1, N.Length l s 2) := by
  exact ThreeBlob.Network.distance_recovery N l s

theorem two_state_covariance (g x₀ x₁ y₀ y₁ : ℝ) :
    twoCov g x₀ x₁ y₀ y₁ = g * (1-g) * (x₁-x₀) * (y₁-y₀) := by
  exact ThreeBlob.two_state_covariance g x₀ x₁ y₀ y₁

theorem metric_covariance_formula (g a b t : ℝ) :
    metricCov g a b t = -(g * (1-g) * t^2) := by
  exact ThreeBlob.metric_covariance_formula g a b t

theorem metric_covariance_negative (g a b t : ℝ) (hg₀ : 0 < g)
    (hg₁ : g < 1) (ht : 0 < t) : metricCov g a b t < 0 := by
  exact ThreeBlob.metric_covariance_negative g a b t hg₀ hg₁ ht

theorem metric_covariance_zero_iff (g a b t : ℝ) :
    metricCov g a b t = 0 ↔ g = 0 ∨ g = 1 ∨ t = 0 := by
  exact ThreeBlob.metric_covariance_zero_iff g a b t

theorem decorated_covariance_formula {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t = covariance w x y - g * (1-g) * t^2 := by
  exact ThreeBlob.decorated_covariance_formula w x y hw g t

theorem independent_noise_covariance_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    covariance (productWeight w v) (fun p => x p.1) (fun p => y p.2) = 0 := by
  exact ThreeBlob.independent_noise_covariance_zero w v x y hw hv

theorem decorated_independent_covariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) (g t : ℝ) :
    decoratedCov (productWeight w v) (fun p => x p.1) (fun p => y p.2) g t =
      -(g * (1-g) * t^2) := by
  exact ThreeBlob.decorated_independent_covariance w v x y hw hv g t

theorem decorated_covariance_negative_iff {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (hw : ∑ i, w i = 1) (g t : ℝ) :
    decoratedCov w x y g t < 0 ↔ covariance w x y < g * (1-g) * t^2 := by
  exact ThreeBlob.decorated_covariance_negative_iff w x y hw g t

theorem observable {V E : Type*} [Fintype E]
    (N : Network V E) (l : E → ℝ) (s : V → Bool) (a : Port) :
    observedArm (N.observations l s) a = N.Length l s a := by
  exact ThreeBlob.Network.observable N l s a

theorem support_range {V E : Type*} [Fintype E] [Fintype V] {w : (V → Bool) → ℝ}
    (N : Network V E) (hp : ∀ s, 0 < w s) (l : E → ℝ) :
    N.support l w = Set.range (N.observations l) := by
  exact ThreeBlob.Network.support_range N hp l

theorem triangle_rows (s : Node → Bool) :
    triangle.ArmEdges s 1 = (if s 3 then {5} else {2,5}) ∧
    triangle.ArmEdges s 2 = (if s 3 then {0,1,2} else {0,1}) := by
  exact ThreeBlob.triangle_rows s

theorem triangle_lengths (l : Arc → ℝ) (s : Node → Bool) :
    (triangle.Length l s 1, triangle.Length l s 2) =
      if s 3 then (l 5, l 0 + l 1 + l 2) else (l 5 + l 2, l 0 + l 1) := by
  exact ThreeBlob.triangle_lengths l s

theorem triangle_signal (l : Arc → ℝ) (g : ℝ) :
    twoCov g (triangle.Length l (fun _ => false) 2) (triangle.Length l (fun _ => true) 2)
      (triangle.Length l (fun _ => false) 1) (triangle.Length l (fun _ => true) 1) =
      -(g * (1 - g) * (l 2)^2) := by
  exact ThreeBlob.triangle_signal l g

theorem triangle_pointwise (l : Arc → ℝ) (ht : 0 < l 2)
    {w : (Node → Bool) → ℝ} (hp : ∀ s, 0 < w s) :
    ¬Network.Rectangular (triangle.support l w) := by
  exact ThreeBlob.triangle_pointwise l ht hp

theorem rectangular_of_star {V E : Type*} {N : Network V E} [Fintype E]
    (hs : N.Star) (l : E → ℝ) :
    Rectangular (Set.range (N.observations l)) := by
  exact ThreeBlob.Network.rectangular_of_star hs l

theorem arms_relabel {V E : Type*} {N : Network V E} {i j : Port} [Fintype E] {l : E → ℝ}
    {e : E} (h : N.Moves e i j) (ht : N.TreeArc e)
    (hc : N.Separated l) : ¬Rectangular (Set.range (N.observations l)) := by
  exact ThreeBlob.Network.arms_relabel h ht hc

theorem detects {V E : Type*} [Fintype E] {l : E → ℝ} [Fintype V] {w : (V → Bool) → ℝ}
    (N : Network V E) (hp : ∀ s, 0 < w s) (hc : N.Separated l) :
    Rectangular (N.support l w) ↔ N.Star := by
  exact ThreeBlob.Network.detects N hp hc

theorem section_null {α : Type*} [Fintype α] (f : (α → ℝ) → ℝ) (hf : Continuous f)
    (d : α → ℝ) (hp : ∀ x : α → ℝ, {t : ℝ | f (x + t • d) = 0}.Finite) :
    ∀ᵐ x, f x ≠ 0 := by
  exact ThreeBlob.Network.section_null f hf d hp

theorem move_length {V E : Type*} [Fintype E] {e : E}
    (N : Network V E) (b : E → ℝ) (he : N.TreeArc e) (s : V → Bool)
    (i : Port) (l : N.Free) (t : ℝ) :
    N.Length (N.metric b (l + t • Pi.single ⟨e,he⟩ (1 : ℝ))) s i =
      N.Length (N.metric b l) s i + t * N.indicator i s e := by
  exact ThreeBlob.Network.move_length N b he s i l t

theorem generic_projection {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) (b : E → ℝ) {B : Type*} [Fintype B]
    (u : {e // N.TreeArc e} ↪ B) :
    ∀ᵐ l : B → ℝ, N.Separated (N.metric b (l ∘ u)) := by
  exact ThreeBlob.Network.generic_projection N b u

theorem generic_lengths {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, N.Separated (N.metric b l) := by
  exact ThreeBlob.Network.generic_lengths N b

theorem metric_identification {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ w : (V → Bool) → ℝ, (∀ s, 0 < w s) →
      (Rectangular (N.support (N.metric b l) w) ↔ N.Star) := by
  exact ThreeBlob.Network.metric_identification N b

theorem switching_positive {V : Type*} [Fintype V]
    {g : V → ℝ} (hg : ∀ x, 0 < g x ∧ g x < 1)
    (s : V → Bool) : 0 < switchingWeight g s := by
  exact ThreeBlob.Network.switching_positive hg s

theorem switching_normalized {V : Type*} [Fintype V]
    (g : V → ℝ) : ∑ s, switchingWeight g s = 1 := by
  exact ThreeBlob.Network.switching_normalized g

theorem dt_identification {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ g : V → ℝ, (∀ x, 0 < g x ∧ g x < 1) →
      (∑ s, switchingWeight g s) = 1 ∧
      (Rectangular (N.support (N.metric b l) (switchingWeight g)) ↔ N.Star) := by
  exact ThreeBlob.Network.dt_identification N b

theorem product_covariance {V : Type*} {i j : Port} [Fintype V]
    (χ : V → Port) (hij : i ≠ j)
    (X Y : (V → Bool) → ℝ)
    (hx : ∀ s t, (∀ w, χ w = i → s w = t w) → X s = X t)
    (hy : ∀ s t, (∀ w, χ w = j → s w = t w) → Y s = Y t)
    (g : V → ℝ) : covariance (switchingWeight g) X Y = 0 := by
  exact ThreeBlob.Network.product_covariance χ hij X Y hx hy g

theorem star_covariance {V E : Type*} {N : Network V E} {i j : Port} [Fintype V]
    [Fintype E] (hs : N.Star) (hij : i ≠ j) (g : V → ℝ)
    (l : E → ℝ) : N.cov (switchingWeight g) l i j = 0 := by
  exact ThreeBlob.Network.star_covariance hs hij g l

theorem covariance_expand {α : Type*} [Fintype α] (w X Y A B : α → ℝ)
    (t : ℝ) (h : ∀ x, A x * B x = 0) :
    covariance w (fun x => X x + t * A x) (fun x => Y x + t * B x) =
      -(mean w A * mean w B) * t ^ 2 + (covariance w X B + covariance w A Y) * t +
        covariance w X Y := by
  exact ThreeBlob.Network.covariance_expand w X Y A B t h

theorem finite_roots (a b c : ℝ) (ha : a ≠ 0) :
    {t : ℝ | a * t^2 + b * t + c = 0}.Finite := by
  exact ThreeBlob.Network.finite_roots a b c ha

theorem covariance_detects {V E : Type*} {N : Network V E} {i j : Port} [Fintype V] [Fintype E] {w : (V → Bool) → ℝ} {e : E}
    (hp : ∀ s, 0 < w s) (he : N.TreeArc e) (hm : N.Moves e i j)
    (b : E → ℝ) :
    ∀ᵐ l : N.Free, N.cov w (N.metric b l) i j ≠ 0 := by
  exact ThreeBlob.Network.covariance_detects hp he hm b

theorem covariance_identification {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) (b : E → ℝ)
    {g : V → ℝ} (hg : ∀ x, 0 < g x ∧ g x < 1) :
    ∀ᵐ l : N.Free, (∀ i j, i ≠ j → N.cov (switchingWeight g) (N.metric b l) i j = 0) ↔
      N.Star := by
  exact ThreeBlob.Network.covariance_identification N b hg

theorem switching_covariance_polynomial {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (cA cB : (H → Bool) → E → ℝ) (g : H → ℝ) (l : E → ℝ) :
    MvPolynomial.eval (Sum.elim g l) (switchingCovariancePoly cA cB) =
      covariance (switchingWeight g) (armLength cA l) (armLength cB l) := by
  exact ThreeBlob.switching_covariance_polynomial cA cB g l

theorem polynomial_exception_proper {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ)
    (i : Fin 3) (a : σ → ℝ) (g t : ℝ) (hg₀ : 0 < g) (hg₁ : g < 1) (ht : 0 < t)
    (hw : MvPolynomial.eval a (P i) = -(g * (1-g) * t^2)) :
    P i ≠ 0 ∧ ∃ b : σ → ℝ, ¬ ∀ j : Fin 3, MvPolynomial.eval b (P j) = 0 := by
  exact ThreeBlob.polynomial_exception_proper P i a g t hg₀ hg₁ ht hw

theorem network_polynomial {V E : Type*}
    [Fintype E] [Fintype V]
    (N : Network V E) (g : V → ℝ) (l : E → ℝ) (i j : Port) :
    MvPolynomial.eval (Sum.elim g l)
      (switchingCovariancePoly (N.indicator i) (N.indicator j)) =
        N.cov (switchingWeight g) l i j := by
  exact ThreeBlob.Network.network_polynomial N g l i j

theorem nonzero_polynomial {V E : Type*} {N : Network V E}
    [Fintype E] [Fintype V]
    (h : ¬N.Star) :
    ∃ i j, i ≠ j ∧ switchingCovariancePoly (N.indicator i) (N.indicator j) ≠ 0 := by
  exact ThreeBlob.Network.nonzero_polynomial h

theorem avoid_sum {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∑ x, w x = 1) (A : Ω → Prop) (m : ℕ) :
    (∑ ω : Fin m → Ω, avoiding w A ω) = (1 - mass w A)^m := by
  exact ThreeBlob.Network.avoid_sum hw A m

theorem coupon_bound {V E : Type*} {N : Network V E} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}
    (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1) (hl : N.Separated l)
    (m : ℕ) : N.failure l w m ≤ N.coupons l w m := by
  exact ThreeBlob.Network.coupon_bound hp hw hl m

theorem witness_bound {V E : Type*} {N : Network V E} {i j : Port} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}
    {e : E} (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (hl : N.Separated l) (hn : ¬ N.Star) (he : N.TreeArc e) (hij : i ≠ j)
    (m : ℕ) :
    N.failure l w m ≤ (1 - mass w (fun s => N.arm s i e))^m +
      (1 - mass w (fun s => N.arm s j e))^m := by
  exact ThreeBlob.Network.witness_bound hp hw hl hn he hij m

theorem support_consistent {V E : Type*} {N : Network V E} [Fintype E] [Fintype V] {l : E → ℝ} {w : (V → Bool) → ℝ}
    (hp : ∀ s, 0 < w s) (hw : ∑ s, w s = 1)
    (hl : N.Separated l) : Tendsto (N.failure l w) atTop (𝓝 0) := by
  exact ThreeBlob.Network.support_consistent hp hw hl

theorem inference {V E : Type*}
    [Fintype E] [Fintype V] (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ w : (V → Bool) → ℝ, (∀ s, 0 < w s) → (∑ s, w s) = 1 →
    (Rectangular (N.support (N.metric b l) w) ↔ N.Star) ∧
    (∀ m, N.failure (N.metric b l) w m ≤ N.coupons (N.metric b l) w m) ∧
    Tendsto (N.failure (N.metric b l) w) atTop (𝓝 0) := by
  exact ThreeBlob.Network.inference N b

theorem simultaneous {B I : Type*} [Fintype B] [Finite I]
    {U A : I → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (A i)]
    (M : ∀ i, Network (U i) (A i)) (b : ∀ i, A i → ℝ)
    (u : ∀ i, {e // (M i).TreeArc e} ↪ B) :
    ∀ᵐ l : B → ℝ, ∀ i, ∀ w : (U i → Bool) → ℝ, (∀ s, 0 < w s) → (∑ s, w s) = 1 →
      (Rectangular ((M i).support ((M i).metric (b i) (l ∘ u i)) w) ↔ (M i).Star) ∧
      Tendsto ((M i).failure ((M i).metric (b i) (l ∘ u i)) w) atTop (𝓝 0) := by
  exact ThreeBlob.Network.simultaneous M b u

theorem cartesian_iff (rows : List Distances) :
    cartesian rows = true ↔ Rectangular (readTriple '' {d | d ∈ rows}) := by
  exact ThreeBlob.cartesian_iff rows

theorem program_identifies {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) {w : (V → Bool) → ℝ} {l : E → ℝ}
    (hp : ∀ s, 0 < w s) (hl : N.Separated l) (rows : List Distances)
    (he : readTriple '' {d | d ∈ rows} = N.support l w) :
    cartesian rows = true ↔ N.Star := by
  exact ThreeBlob.program_identifies N hp hl rows he

end ThreeBlobChallenge
