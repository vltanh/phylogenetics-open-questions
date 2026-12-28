import ClockSearch.Main

noncomputable section
open scoped BigOperators Classical
namespace ClockSearchChallenge
open ClockSearch

theorem unit_product {M : Type*} (s : Finset M) {z : M → ℝ} (hz : Cube z) :
    0 ≤ ∏ i ∈ s, z i ∧ (∏ i ∈ s, z i) ≤ 1 := by
  exact ClockSearch.unit_product (M := M) (s := s) (z := z) (hz := hz)

theorem product_lipschitz {M : Type*} (s : Finset M) {z w : M → ℝ}
    (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ i, |z i-w i| ≤ δ) :
    |(∏ i ∈ s, z i)-(∏ i ∈ s, w i)| ≤ s.card*δ := by
  exact ClockSearch.product_lipschitz (M := M) (s := s) (z := z) (w := w) (hz := hz) (hw := hw) (δ := δ) (hδ := hδ) (hzw := hzw)

theorem rank_lift_cube {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Cube z) : Cube (rankLift ranks z) := by
  exact ClockSearch.rank_lift_cube (E := E) (M := M) (ranks := ranks) (z := z) (hz := hz)

theorem interior_edge_fidelity {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) (e : E) (he : (ranks e).Nonempty) :
    0 < rankLift ranks z e ∧ rankLift ranks z e < 1 := by
  exact ClockSearch.interior_edge_fidelity (E := E) (M := M) (ranks := ranks) (z := z) (hz := hz) (e := e) (he := he)

theorem ranked_likelihood_bounds {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z) :
    0 ≤ rankedLikelihood π t ranks data z ∧ rankedLikelihood π t ranks data z ≤ 1 := by
  exact ClockSearch.ranked_likelihood_bounds (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data) (z := z) (hz := hz)

theorem ranked_likelihood_lipschitz {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    CubeLipschitz (rankedLikelihood π t ranks data)
      ((N:ℝ)*t.edges*Fintype.card M) := by
  exact ClockSearch.ranked_likelihood_lipschitz (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data)

theorem height_difference {m a b : ℕ} (δ : Fin m → ℝ) (hab : a ≤ b) :
    height δ b-height δ a = ∑ i ∈ crossingRanks m a b, δ i := by
  exact ClockSearch.height_difference (m := m) (a := a) (b := b) (δ := δ) (hab := hab)

theorem positive_increments_strict_heights {m a b : ℕ} (δ : Fin m → ℝ)
    (hδ : ∀ i, 0 < δ i) (hab : a < b) (hb : b ≤ m) : height δ a < height δ b := by
  exact ClockSearch.positive_increments_strict_heights (m := m) (a := a) (b := b) (δ := δ) (hδ := hδ) (hab := hab) (hb := hb)

theorem exponential_rank_product {E M : Type*} (ranks : E → Finset M)
    (δ : M → ℝ) (e : E) :
    rankLift ranks (fun i => Real.exp (-δ i)) e =
      Real.exp (-(∑ i ∈ ranks e, δ i)) := by
  exact ClockSearch.exponential_rank_product (E := E) (M := M) (ranks := ranks) (δ := δ) (e := e)

theorem nonnegative_increments_cube {M : Type*} (δ : M → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    Cube (fun i => Real.exp (-δ i)) := by
  exact ClockSearch.nonnegative_increments_cube (M := M) (δ := δ) (hδ := hδ)

theorem interior_clock_realization {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) :
    ∃ δ : M → ℝ, (∀ i, 0 < δ i) ∧
      ∀ e, Real.exp (-(∑ i ∈ ranks e, δ i)) = rankLift ranks z e := by
  exact ClockSearch.interior_clock_realization (E := E) (M := M) (ranks := ranks) (z := z) (hz := hz)

theorem interiorize_bounds {M : Type*} {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧ ∀ i, |interiorize δ z i-z i| ≤ δ := by
  exact ClockSearch.interiorize_bounds (M := M) (z := z) (hz := hz) (δ := δ) (hδ := hδ) (hsmall := hsmall)

theorem interiorize_likelihood {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧
    |rankedLikelihood π t ranks data (interiorize δ z)-rankedLikelihood π t ranks data z|
      ≤ ((N:ℝ)*t.edges*Fintype.card M)*δ := by
  exact ClockSearch.interiorize_likelihood (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data) (z := z) (hz := hz) (δ := δ) (hδ := hδ) (hsmall := hsmall)

theorem prune_positive {S E A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (π : Stationary S) {z : E → ℝ} (hz : Cube z) (y : A → S)
    (t : Tree E A) (hpend : PendantInterior z t) (s : S) : 0 < prune π 1 z y t s := by
  exact ClockSearch.prune_positive (S := S) (E := E) (A := A) (π := π) (z := z) (hz := hz) (y := y) (t := t) (hpend := hpend) (s := s)

theorem ranked_likelihood_positive {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (hspans : PendantSpans ranks t) (data : Fin N → A → S)
    {z : M → ℝ} (hz : Interior z) : 0 < rankedLikelihood π t ranks data z := by
  exact ClockSearch.ranked_likelihood_positive (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (hspans := hspans) (data := data) (z := z) (hz := hz)

theorem ranked_likelihood_continuous {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) : Continuous (rankedLikelihood π t ranks data) := by
  exact ClockSearch.ranked_likelihood_continuous (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data)

theorem ranked_cube_maximum {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    ∃ z : M → ℝ, Cube z ∧
      ∀ w, Cube w → rankedLikelihood π t ranks data w ≤ rankedLikelihood π t ranks data z := by
  exact ClockSearch.ranked_cube_maximum (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data)

theorem finite_chart_maximum {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] {N : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) :
    ∃ t : T, ∃ z : M → ℝ, Cube z ∧
      ∀ u w, Cube w → rankedLikelihood π (trees u) (ranks u) data w ≤
        rankedLikelihood π (trees t) (ranks t) data z := by
  exact ClockSearch.finite_chart_maximum (S := S) (E := E) (A := A) (M := M) (T := T) (N := N) (π := π) (trees := trees) (ranks := ranks) (data := data)

theorem interior_grid_bounds {M : Type*} (q : ℕ) (v : M → Fin (q+1)) :
    Interior (interiorGrid q v) := by
  exact ClockSearch.interior_grid_bounds (M := M) (q := q) (v := v)

theorem interior_grid_cover {M : Type*} (q : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (q+1), ∀ i, |z i-interiorGrid q v i| ≤ 2/((q:ℝ)+2) := by
  exact ClockSearch.interior_grid_cover (M := M) (q := q) (z := z) (hz := hz)

theorem finite_grid_epsilon {T M : Type*} [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → f u z ≤ f t (interiorGrid q v)+ε := by
  exact ClockSearch.finite_grid_epsilon (T := T) (M := M) (f := f) (C := C) (ε := ε) (hC := hC) (hε := hε) (hf := hf)

theorem finite_clock_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] [Fintype T] [Nonempty T] {N D : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hD : ∀ t, (trees t).edges ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
        rankedLikelihood π (trees t) (ranks t) data (interiorGrid q v)+ε := by
  exact ClockSearch.finite_clock_epsilon (S := S) (E := E) (A := A) (M := M) (T := T) (N := N) (D := D) (π := π) (trees := trees) (ranks := ranks) (data := data) (hD := hD) (ε := ε) (hε := hε)

theorem finite_edge_upper_bounds {M : Type*} [Fintype M]
    (f : (M → ℝ) → ℝ) {C B : ℝ} (hC : 0 ≤ C) (hf : CubeLipschitz f C) :
    (∀ z, Cube z → f z ≤ B) ↔ (∀ z, Interior z → f z ≤ B) := by
  exact ClockSearch.finite_edge_upper_bounds (M := M) (f := f) (C := C) (B := B) (hC := hC) (hf := hf)

theorem finite_dyadic_depth {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε := by
  exact ClockSearch.finite_dyadic_depth (C := C) (ε := ε) (hC := hC) (hε := hε)

theorem projected_mass_nonnegative {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    0 ≤ projectedMass mass observe x := by
  exact ClockSearch.projected_mass_nonnegative (Ω := Ω) (X := X) (mass := mass) (observe := observe) (hmass := hmass) (x := x)

theorem projected_mass_probability {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (htotal : ∑ ω, mass ω = 1) :
    ∑ x, projectedMass mass observe x = 1 := by
  exact ClockSearch.projected_mass_probability (Ω := Ω) (X := X) (mass := mass) (observe := observe) (htotal := htotal)

theorem projection_dominates {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y]
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    projectedMass mass observe x ≤
      projectedMass mass (restriction ∘ observe) (restriction x) := by
  exact ClockSearch.projection_dominates (Ω := Ω) (X := X) (Y := Y) (mass := mass) (observe := observe) (restriction := restriction) (hmass := hmass) (x := x)

theorem projected_likelihood_bound {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (data : Fin N → X) :
    sampleProduct (projectedMass mass observe) data ≤
      sampleProduct (projectedMass mass (restriction ∘ observe)) (restriction ∘ data) := by
  exact ClockSearch.projected_likelihood_bound (Ω := Ω) (X := X) (Y := Y) (N := N) (mass := mass) (observe := observe) (restriction := restriction) (hmass := hmass) (data := data)

theorem completion_class_bound {Θ Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Θ → Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (data : Fin N → X) (region : Set Θ) (U : ℝ)
    (hmass : ∀ θ ∈ region, ∀ ω, 0 ≤ mass θ ω)
    (hprefix : ∀ θ ∈ region,
      sampleProduct (projectedMass (mass θ) (restriction ∘ observe)) (restriction ∘ data) ≤ U) :
    ∀ θ ∈ region, sampleProduct (projectedMass (mass θ) observe) data ≤ U := by
  exact ClockSearch.completion_class_bound (Θ := Θ) (Ω := Ω) (X := X) (Y := Y) (N := N) (mass := mass) (observe := observe) (restriction := restriction) (data := data) (region := region) (U := U) (hmass := hmass) (hprefix := hprefix)

theorem monotone_class_bound {Θ : Type*} (L : Θ → ℝ) (parent child : Set Θ)
    (U V : ℝ) (hsub : child ⊆ parent)
    (hU : ∀ θ ∈ parent, L θ ≤ U) (hV : ∀ θ ∈ child, L θ ≤ V) :
    (∀ θ ∈ child, L θ ≤ min U V) ∧ min U V ≤ U := by
  exact ClockSearch.monotone_class_bound (Θ := Θ) (L := L) (parent := parent) (child := child) (U := U) (V := V) (hsub := hsub) (hU := hU) (hV := hV)

theorem prune_completion_class {Θ : Type*} (L : Θ → ℝ) (region : Set Θ)
    (U incumbent : ℝ) (hU : ∀ θ ∈ region, L θ ≤ U) (hcut : U < incumbent) :
    ∀ θ ∈ region, L θ < incumbent := by
  exact ClockSearch.prune_completion_class (Θ := Θ) (L := L) (region := region) (U := U) (incumbent := incumbent) (hU := hU) (hcut := hcut)

theorem ordered_relative_likelihood {X : Type*} {N : ℕ}
    (p : X → ℝ) (data : Fin N → X) (q : ℝ) :
    sampleProduct (fun x => p x/q) data = sampleProduct p data/q^N := by
  exact ClockSearch.ordered_relative_likelihood (X := X) (N := N) (p := p) (data := data) (q := q)

theorem refresh_average (S : Type*) [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) : average π (refresh π x f) = average π f := by
  exact ClockSearch.refresh_average (S := S) (π := π) (x := x) (f := f)

theorem refresh_semigroup {S : Type*} [Fintype S]
    (π : Stationary S) (x y : ℝ) (f : S → ℝ) (s : S) :
    refresh π x (refresh π y f) s = refresh π (x*y) f s := by
  exact ClockSearch.refresh_semigroup (S := S) (π := π) (x := x) (y := y) (f := f) (s := s)

theorem upper_kernel_bounds {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (s v : S) : 0 ≤ upperKernel π a b s v ∧ upperKernel π a b s v ≤ 1 := by
  exact ClockSearch.upper_kernel_bounds (S := S) (π := π) (a := a) (b := b) (ha := ha) (hb := hb) (s := s) (v := v)

theorem upper_kernel_dominates {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (s v : S) :
    z*(if s=v then 1 else 0)+(1-z)*π.prob v ≤ upperKernel π a b s v := by
  exact ClockSearch.upper_kernel_dominates (S := S) (π := π) (a := a) (b := b) (z := z) (haz := haz) (hzb := hzb) (s := s) (v := v)

theorem upper_prune_bounds {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ upperPrune π lo hi y t s ∧ upperPrune π lo hi y t s ≤ 1 := by
  exact ClockSearch.upper_prune_bounds (S := S) (E := E) (A := A) (π := π) (lo := lo) (hi := hi) (hlo := hlo) (hhi := hhi) (y := y) (t := t) (s := s)

theorem interval_prune_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) (s : S) :
    prune π 1 z y t s ≤ upperPrune π lo hi y t s := by
  exact ClockSearch.interval_prune_upper (S := S) (E := E) (A := A) (π := π) (lo := lo) (hi := hi) (z := z) (hlo := hlo) (hhi := hhi) (hz := hz) (hbox := hbox) (y := y) (t := t) (s := s)

theorem interval_site_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) :
    siteProb π 1 t z y ≤ upperSite π t lo hi y := by
  exact ClockSearch.interval_site_upper (S := S) (E := E) (A := A) (π := π) (lo := lo) (hi := hi) (z := z) (hlo := hlo) (hhi := hhi) (hz := hz) (hbox := hbox) (y := y) (t := t)

theorem rank_interval_contains {E M : Type*} (ranks : E → Finset M)
    {lo hi z : M → ℝ} (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z)
    (hbox : BoxContains lo hi z) :
    BoxContains (rankLift ranks lo) (rankLift ranks hi) (rankLift ranks z) := by
  exact ClockSearch.rank_interval_contains (E := E) (M := M) (ranks := ranks) (lo := lo) (hi := hi) (z := z) (hlo := hlo) (hhi := hhi) (hz := hz) (hbox := hbox)

theorem interval_likelihood_upper {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z) (hbox : BoxContains lo hi z) :
    rankedLikelihood π t ranks data z ≤
      ∏ j, upperSite π t (rankLift ranks lo) (rankLift ranks hi) (data j) := by
  exact ClockSearch.interval_likelihood_upper (S := S) (E := E) (A := A) (M := M) (N := N) (π := π) (t := t) (ranks := ranks) (data := data) (lo := lo) (hi := hi) (z := z) (hlo := hlo) (hhi := hhi) (hz := hz) (hbox := hbox)

theorem box_midpoint_interior {M : Type*} {lo hi : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i) :
    Interior (boxCenter lo hi) := by
  exact ClockSearch.box_midpoint_interior (M := M) (lo := lo) (hi := hi) (hlo := hlo) (hhi := hhi) (hstrict := hstrict)

theorem box_midpoint_distance {M : Type*} {lo hi z : M → ℝ} {r : ℝ}
    (hz : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    ∀ i, |z i-boxCenter lo hi i| ≤ r := by
  exact ClockSearch.box_midpoint_distance (M := M) (lo := lo) (hi := hi) (z := z) (r := r) (hz := hz) (hwidth := hwidth)

theorem midpoint_upper_certificate {M : Type*} (f : (M → ℝ) → ℝ) {C r : ℝ}
    (hf : CubeLipschitz f C) (hr : 0 ≤ r) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i)
    (hz : Cube z) (hbox : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    f z ≤ f (boxCenter lo hi)+C*r := by
  exact ClockSearch.midpoint_upper_certificate (M := M) (f := f) (C := C) (r := r) (hf := hf) (hr := hr) (lo := lo) (hi := hi) (z := z) (hlo := hlo) (hhi := hhi) (hstrict := hstrict) (hz := hz) (hbox := hbox) (hwidth := hwidth)

theorem box_bisect_cover {M : Type*} [DecidableEq M]
    (lo hi z : M → ℝ) (j : M) (hbox : BoxContains lo hi z) :
    BoxContains lo (Function.update hi j ((lo j+hi j)/2)) z ∨
    BoxContains (Function.update lo j ((lo j+hi j)/2)) hi z := by
  exact ClockSearch.box_bisect_cover (M := M) (lo := lo) (hi := hi) (z := z) (j := j) (hbox := hbox)

theorem scalar_grid_cover {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ v : Fin q, (v:ℝ)/(q:ℝ) ≤ x ∧ x ≤ ((v:ℝ)+1)/(q:ℝ) := by
  exact ClockSearch.scalar_grid_cover (q := q) (hq := hq) (x := x) (hx := hx)

theorem dyadic_grid_cover {M : Type*} (D : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (2^D), BoxContains (gridLo (2^D) v) (gridHi (2^D) v) z := by
  exact ClockSearch.dyadic_grid_cover (M := M) (D := D) (z := z) (hz := hz)

theorem grid_box_properties {M : Type*} {q : ℕ} (hq : 0 < q) (v : M → Fin q) :
    Cube (gridLo q v) ∧ Cube (gridHi q v) ∧
    (∀ i, gridLo q v i < gridHi q v i) ∧
    ∀ i, gridHi q v i-gridLo q v i = 1/(q:ℝ) := by
  exact ClockSearch.grid_box_properties (M := M) (q := q) (hq := hq) (v := v)

theorem finite_dyadic_epsilon {T M : Type*}
    [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → f u z ≤
          f t (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  exact ClockSearch.finite_dyadic_epsilon (T := T) (M := M) (f := f) (C := C) (ε := ε) (hC := hC) (hε := hε) (hf := hf)

theorem no_expansion_at_depth {C ε value incumbent upper : ℝ} {D : ℕ}
    (hdepth : C/(2:ℝ)^(D+1) ≤ ε) (hvalue : value ≤ incumbent)
    (hupper : upper ≤ value+C/(2:ℝ)^(D+1)) :
    ¬incumbent+ε < upper := by
  exact ClockSearch.no_expansion_at_depth (C := C) (ε := ε) (value := value) (incumbent := incumbent) (upper := upper) (D := D) (hdepth := hdepth) (hvalue := hvalue) (hupper := hupper)

theorem split_depth_cap {M : Type*} [DecidableEq M] (depth : M → ℕ)
    (D : ℕ) (j : M) (hcap : ∀ i, depth i ≤ D)
    (hmin : ∀ i, depth j ≤ depth i) (hbelow : ∃ i, depth i < D) :
    ∀ i, Function.update depth j (depth j+1) i ≤ D := by
  exact ClockSearch.split_depth_cap (M := M) (depth := depth) (D := D) (j := j) (hcap := hcap) (hmin := hmin) (hbelow := hbelow)

theorem total_depth_cap {M : Type*} [Fintype M] (depth : M → ℕ)
    (D : ℕ) (hcap : ∀ i, depth i ≤ D) :
    (∑ i, depth i) ≤ Fintype.card M*D := by
  exact ClockSearch.total_depth_cap (M := M) (depth := depth) (D := D) (hcap := hcap)

theorem finite_state_count {T M : Type*} [Fintype T] [Fintype M] (D : ℕ) :
    Fintype.card (T × ((M → Fin (D+1)) × (M → Fin (2^D)))) =
      Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  exact ClockSearch.finite_state_count (T := T) (M := M) (D := D)

theorem finite_visited_bound {T M : Type*} [Fintype T] [Fintype M] (D : ℕ)
    (visited : List (T × ((M → Fin (D+1)) × (M → Fin (2^D)))))
    (hvisited : visited.Nodup) :
    visited.length ≤ Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  exact ClockSearch.finite_visited_bound (T := T) (M := M) (D := D) (visited := visited) (hvisited := hvisited)

theorem global_epsilon_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    (incumbent ε : ℝ) (hε : 0 ≤ ε)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ incumbent+ε) :
    ∀ θ, L θ ≤ incumbent+ε := by
  exact ClockSearch.global_epsilon_certificate (Θ := Θ) (B := B) (L := L) (U := U) (incumbent := incumbent) (ε := ε) (hε := hε) (hcover := hcover) (hstop := hstop)

theorem relative_global_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    {incumbent ρ : ℝ} (hinc : 0 ≤ incumbent) (hρ : 0 ≤ ρ)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ (1+ρ)*incumbent) :
    ∀ θ, L θ ≤ (1+ρ)*incumbent := by
  exact ClockSearch.relative_global_certificate (Θ := Θ) (B := B) (L := L) (U := U) (incumbent := incumbent) (ρ := ρ) (hinc := hinc) (hρ := hρ) (hcover := hcover) (hstop := hstop)

theorem relative_depth {C ρ initial : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hinit : 0 < initial) :
    ∃ D : ℕ, ∀ incumbent, initial ≤ incumbent → C/(2:ℝ)^(D+1) ≤ ρ*incumbent := by
  exact ClockSearch.relative_depth (C := C) (ρ := ρ) (initial := initial) (hC := hC) (hρ := hρ) (hinit := hinit)

theorem relative_interval_ratio {upper incumbent ρ : ℝ} (hinc : 0 < incumbent)
    (hstop : upper ≤ (1+ρ)*incumbent) : upper/incumbent ≤ 1+ρ := by
  exact ClockSearch.relative_interval_ratio (upper := upper) (incumbent := incumbent) (ρ := ρ) (hinc := hinc) (hstop := hstop)

theorem finite_clock_dyadic_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype M] [Fintype T] [Nonempty T] {N B : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hB : ∀ t, (trees t).edges ≤ B)
    (hspans : ∀ t, PendantSpans (ranks t) (trees t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ((N:ℝ)*B*Fintype.card M)/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        0 < rankedLikelihood π (trees t) (ranks t) data
          (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
          rankedLikelihood π (trees t) (ranks t) data
            (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  exact ClockSearch.finite_clock_dyadic_epsilon (S := S) (E := E) (A := A) (M := M) (T := T) (N := N) (B := B) (π := π) (trees := trees) (ranks := ranks) (data := data) (hB := hB) (hspans := hspans) (ε := ε) (hε := hε)

end ClockSearchChallenge
