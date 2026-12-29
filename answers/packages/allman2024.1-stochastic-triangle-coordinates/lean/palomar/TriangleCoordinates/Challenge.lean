module

public import TriangleCoordinates.Defs
public import TriangleCoordinates.RootDefs
public import TriangleCoordinates.NetworkDefs
public import TriangleCoordinates.IncidenceDefs
public import TriangleCoordinates.PlanDefs

@[expose] public section
namespace TriangleCoordinatesChallenge
open TriangleCoordinates Polynomial

theorem delta_observe (p : Parameters) :
    delta (observe p) = p.l₂*p.l₃*p.g*(1-p.g)*(1-p.x)^2 := by
  sorry

theorem radius_eq (p : Parameters) : radius p = p.l₃*p.g*(1-p.x) := by
  sorry

theorem U_observe (p : Parameters) : U (observe p) (radius p) = p.l₂*radius p := by
  sorry

theorem V_observe (p : Parameters) : V (observe p) (radius p) = p.l₃ := by
  sorry

theorem W_observe (p : Parameters) :
    W (observe p) (radius p) = p.l₂*p.l₃*(1-p.x)*radius p := by
  sorry

theorem P_observe (p : Parameters) :
    P (observe p) (radius p) = radius p*delta (observe p)*p.l₁ := by
  sorry

theorem H₁_observe (p : Parameters) :
    H₁ (observe p) (radius p) = p.l₁*p.l₂*p.h₁*(radius p)^3 := by
  sorry

theorem H₂_observe (p : Parameters) :
    H₂ (observe p) (radius p) = p.l₁*p.l₃*p.h₂*(delta (observe p))^2 := by
  sorry

theorem W_split (o : Coordinates) (r : ℝ) :
    W o r = U o r*r+delta o*V o r := by
  sorry

theorem c_identity (o : Coordinates) (r : ℝ) :
    (U o r)^2+delta o*o.f = o.c*W o r := by
  sorry

theorem d_identity (o : Coordinates) (r : ℝ) :
    delta o*(V o r)^2+o.f*r^2 = o.d*W o r := by
  sorry

theorem a_identity (o : Coordinates) (r : ℝ) :
    (U o r)^2*H₁ o r + 2*P o r*(U o r)^2*V o r + o.f*r*H₂ o r =
      o.a*r*(W o r)^2 := by
  sorry

theorem b_identity (o : Coordinates) (r : ℝ) :
    U o r*H₁ o r + V o r*H₂ o r + P o r*(3*U o r*V o r-o.f*r) =
      o.b*(W o r)^2 := by
  sorry

theorem e_identity (o : Coordinates) (r : ℝ) :
    o.f*r*H₁ o r + 2*P o r*U o r*(V o r)^2 + (V o r)^2*H₂ o r =
      o.e*(W o r)^2 := by
  sorry

theorem positive_of_stochastic (p : Parameters) (hp : Stochastic p) : Positive p := by
  sorry

theorem regular_of_basic (o : Coordinates) (ho : Basic o) : Regular o := by
  sorry

theorem allowed_of_feasible (o : Coordinates) (r : ℝ) (hr : Feasible o r) :
    Allowed o r := by
  sorry

theorem observe_regular (p : Parameters) (hp : Positive p) : Regular (observe p) := by
  sorry

theorem observe_basic (p : Parameters) (hp : Stochastic p) : Basic (observe p) := by
  sorry

theorem radius_positive (p : Parameters) (hp : Positive p) : 0 < radius p := by
  sorry

theorem radius_pos (p : Parameters) (hp : Stochastic p) : 0 < radius p := by
  sorry

theorem observe_allowed (p : Parameters) (hp : Positive p) :
    Allowed (observe p) (radius p) := by
  sorry

theorem observe_feasible (p : Parameters) (hp : Stochastic p) :
    Feasible (observe p) (radius p) := by
  sorry

theorem recover_positive (o : Coordinates) (r : ℝ) (ho : Regular o)
    (hr : Allowed o r) : Positive (recover o r) := by
  sorry

theorem recover_stochastic (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : Stochastic (recover o r) := by
  sorry

theorem observe_a (p : Parameters) :
    (observe p).a = p.l₂*(weight₁ p+2*crossWeight p+p.x*weight₂ p) := by
  sorry

theorem observe_b (p : Parameters) :
    (observe p).b = weight₁ p+weight₂ p+(3-p.x)*crossWeight p := by
  sorry

theorem observe_e (p : Parameters) :
    (observe p).e = p.l₃*(p.x*weight₁ p+2*crossWeight p+weight₂ p) := by
  sorry

theorem recover_complement (o : Coordinates) (r : ℝ) (hW : W o r ≠ 0) :
    1-(recover o r).g = delta o*V o r/W o r := by
  sorry

theorem recover_weight₁ (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hU : U o r ≠ 0)
    (hP : P o r ≠ 0) (hW : W o r ≠ 0) :
    weight₁ (recover o r) = U o r*H₁ o r/(W o r)^2 := by
  sorry

theorem recover_weight₂ (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hV : V o r ≠ 0)
    (hP : P o r ≠ 0) (hW : W o r ≠ 0) :
    weight₂ (recover o r) = V o r*H₂ o r/(W o r)^2 := by
  sorry

theorem recover_crossWeight (o : Coordinates) (r : ℝ)
    (hr : r ≠ 0) (hD : delta o ≠ 0) (hW : W o r ≠ 0) :
    crossWeight (recover o r) = P o r*U o r*V o r/(W o r)^2 := by
  sorry

theorem observe_recover_allowed (o : Coordinates) (r : ℝ) (ho : Regular o)
    (hfeas : Allowed o r) : observe (recover o r) = o := by
  sorry

theorem recover_observe_positive (p : Parameters) (hp : Positive p) :
    recover (observe p) (radius p) = p := by
  sorry

theorem radius_recover_allowed (o : Coordinates) (r : ℝ) (ho : Regular o)
    (hr : Allowed o r) : radius (recover o r) = r := by
  sorry

theorem observe_recover (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : observe (recover o r) = o := by
  sorry

theorem recover_observe (p : Parameters) (hp : Stochastic p) :
    recover (observe p) (radius p) = p := by
  sorry

theorem radius_recover (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : radius (recover o r) = r := by
  sorry

theorem stochastic_image (o : Coordinates) :
    (∃ p : Parameters, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r : ℝ, Feasible o r := by
  sorry

theorem fibre_characterization (o : Coordinates) (ho : Basic o) (p : Parameters) :
    (Stochastic p ∧ observe p = o) ↔
      ∃ r : ℝ, Feasible o r ∧ recover o r = p := by
  sorry

theorem recover_injective (o : Coordinates) (ho : Basic o) (r s : ℝ)
    (hr : Feasible o r) (hs : Feasible o s)
    (heq : recover o r = recover o s) : r = s := by
  sorry

theorem objective_values (F : Coordinates → ℝ) (z : ℝ) :
    (∃ p : Parameters, Stochastic p ∧ F (observe p) = z) ↔
      ∃ o : Coordinates, Basic o ∧ (∃ r : ℝ, Feasible o r) ∧ F o = z := by
  sorry

theorem feasible_interval (o : Coordinates) (r : ℝ) (ho : Basic o)
    (hr : Feasible o r) : delta o/(1-o.c) < r ∧ r < 1-o.d := by
  sorry

theorem feasible_signs (o : Coordinates) (r : ℝ) (ho : Basic o) :
    Feasible o r ↔
      delta o/(1-o.c) < r ∧ r < 1-o.d ∧
      0 < P o r ∧ 0 < r*delta o-P o r ∧
      0 < H₁ o r ∧ 0 ≤ r*P o r*U o r-delta o*H₁ o r ∧
      0 < H₂ o r ∧ 0 ≤ P o r*V o r*delta o-r*H₂ o r := by
  sorry

theorem degree_bounds (o : Coordinates) :
    (pp o).natDegree ≤ 2 ∧ (X*C (delta o) - pp o).natDegree ≤ 2 ∧
    (hp₁ o).natDegree ≤ 3 ∧ (hp₂ o).natDegree ≤ 3 ∧
    (X*pp o*up o-C (delta o)*hp₁ o).natDegree ≤ 4 ∧
    (pp o*vp o*C (delta o)-X*hp₂ o).natDegree ≤ 4 := by
  sorry

theorem roots_bound (l : List (Polynomial ℝ)) :
    (rootsOf l).card ≤ (l.map Polynomial.natDegree).sum := by
  sorry

theorem root_count (o : Coordinates) : (rootsOf (strictTests o ++ weakTests o)).card ≤ 18 := by
  sorry

theorem root_mem (p : Polynomial ℝ) (l : List (Polynomial ℝ)) (hp : p ∈ l)
    (hn : p ≠ 0) (x : ℝ) (hx : p.eval x = 0) : x ∈ rootsOf l := by
  sorry

theorem root_tests (o : Coordinates) (ho : Basic o) (r : ℝ) :
    Feasible o r ↔ delta o/(1-o.c) < r ∧ r < 1-o.d ∧
    (∀ p ∈ strictTests o, 0 < p.eval r) ∧ (∀ p ∈ weakTests o, 0 ≤ p.eval r) := by
  sorry

theorem neighbouring_cuts (s : Finset ℝ) (l r x : ℝ)
    (hl : l ∈ s) (hr : r ∈ s) (hx : x ∉ s) (hb : l < x ∧ x < r) :
    ∃ a b, adjacent s a b ∧ l ≤ a ∧ a < x ∧ x < b ∧ b ≤ r := by
  sorry

theorem signs_in_cell (o : Coordinates) (p : Polynomial ℝ)
    (hp : p ∈ strictTests o ++ weakTests o) (a b x y : ℝ)
    (hc : adjacent (cuts o) a b) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (0 < p.eval x → 0 < p.eval y) ∧ (0 ≤ p.eval x → 0 ≤ p.eval y) := by
  sorry

theorem finite_witness (o : Coordinates) (ho : Basic o) :
    (∃ x, Feasible o x) ↔ ∃ x ∈ samples (cuts o), Feasible o x := by
  sorry

theorem finite_image (o : Coordinates) :
    (∃ p, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r ∈ samples (cuts o), Feasible o r := by
  sorry

theorem noninterval_example :
    let o : Coordinates := ⟨7/18,20/27,1/2,2/3,68/135,3/10⟩
    Basic o ∧ Feasible o (2/15) ∧ Feasible o (3/10) ∧
      ¬Feasible o (1/5) ∧ (2/15 : ℝ) < 1/5 ∧ (1/5 : ℝ) < 3/10 := by
  sorry

theorem example_range (r : ℝ) :
    let o : Coordinates := ⟨7/18,20/27,1/2,2/3,68/135,3/10⟩
    Feasible o r ↔ r = 2/15 ∨ (4/15 ≤ r ∧ r < 1/3) := by
  sorry

theorem gain_bounds (q : Core) (hq : valid q) (t : Port) :
    0 < gain q t ∧ gain q t ≤ 5/4 := by
  sorry

theorem normalized_positive (q : Core) (hq : valid q) :
    Positive (normalized q) := by
  sorry

theorem anchor_entries (p : Parameters) :
    (observe p).b = p.l₁*gain (core p) .A ∧
    (observe p).c = p.l₂*gain (core p) .B ∧
    (observe p).d = p.l₃*gain (core p) .C := by
  sorry

theorem normalized_obs (q : Core) (hq : valid q) :
    observe (normalized q) = unitObs (ratios q) := by
  sorry

theorem normalized_unique (p : Parameters) (hp : Positive p) (s : Ratios)
    (he : observe p = unitObs s) : valid (core p) ∧ normalized (core p) = p := by
  sorry

theorem scale_identity (q : Core) (hq : valid q) (m : Port → ℝ) :
    observe (attach q (fun t => m t / gain q t)) = scaleObs (ratios q) m := by
  sorry

theorem shift_admissible (q : Core) (hq : valid q) :
    admissible (ratios q) (shift q) ∧ liftCore (ratios q) (shift q) = q := by
  sorry

theorem lift_admissible (s : Ratios) (r : ℝ) (h : admissible s r) :
    valid (liftCore s r) ∧ ratios (liftCore s r) = s ∧ shift (liftCore s r) = r := by
  sorry

theorem gain_formulas (s : Ratios) (r : ℝ) (hr : admissible s r) :
    let o := unitObs s
    gain (liftCore s r) .A = r*delta o/P o r ∧
    gain (liftCore s r) .B = r/U o r ∧
    gain (liftCore s r) .C = 1/(1+r) := by
  sorry

theorem port_bound (r : ℝ) :
    let s : Ratios := ⟨21/20,51/50,9/10⟩
    admissible s r → gain (liftCore s r) .C ≤ 5/6 := by
  sorry

theorem shared_example (z : ℝ) :
    let s : Ratios := ⟨21/20,51/50,9/10⟩
    let ok := fun r => admissible s r ∧ 20/27 < gain (liftCore s r) .A ∧
      1/2 < gain (liftCore s r) .B
    (∃ r u, ok r ∧ ok u ∧ 0 < z ∧ z <
      gain (liftCore s r) .C * gain (liftCore s u) .C) ↔ 0 < z ∧ z < 25/36 := by
  sorry

theorem capacity_pos {I E : Type} (w : Wiring I E) (q : I → Core)
    (hq : ∀ i, valid (q i)) (e : E) : 0 < capacity w q e := by
  sorry

theorem project_candidate {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : candidate (project w p) (shifts p) = p.cycle := by
  sorry

theorem project_accepts {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : accepts w (project w p) (shifts p) := by
  sorry

theorem decode_project {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) : decode w (project w p) (shifts p) = p := by
  sorry

theorem decode_valid {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : stochasticNetwork (decode w s r) := by
  sorry

theorem project_decode {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : project w (decode w s r) = s := by
  sorry

theorem shifts_decode {I E : Type} (w : Wiring I E) (s : Search I E)
    (r : I → ℝ) (hr : accepts w s r) : shifts (decode w s r) = r := by
  sorry

theorem network_image {I E : Type} (w : Wiring I E) (s : Search I E) :
    (∃ p, stochasticNetwork p ∧ project w p = s) ↔ ∃ r, accepts w s r := by
  sorry

theorem network_fibre {I E : Type} (w : Wiring I E) (s : Search I E) (p : Config I E) :
    (stochasticNetwork p ∧ project w p = s) ↔ ∃! r, accepts w s r ∧ decode w s r = p := by
  sorry

theorem network_dimension {I E : Type} [Fintype I] [Fintype E] [Nonempty I]
    (k : ℕ) : k + 3*Fintype.card I + Fintype.card E <
      k + 4*Fintype.card I + Fintype.card E := by
  sorry

theorem join_onto {I E : Type} (w : Wiring I E) (z : E → ℝ) :
    ∃ m : I → Port → ℝ, join w m = z := by
  sorry

theorem join_div {I E : Type} (w : Wiring I E) (m v : I → Port → ℝ) (e : E) :
    join w (fun i t => m i t / v i t) e = join w m e / join w v e := by
  sorry

theorem represent {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) (m : I → Port → ℝ)
    (hm : join w m = (project w p).weight) :
    ∃ u : I → Parameters, assemble w u = p ∧
      ∀ i, observe (u i) = scaleObs ((project w p).shape i) (m i) := by
  sorry

theorem replace_finite {I E Z : Type} (w : Wiring I E) (cf : Config I E → Z)
    (hf : factors w cf) (a : Finset I) (p q : I → Parameters)
    (he : ∀ i, observe (p i) = observe (q i)) (hs : ∀ i, i ∉ a → p i = q i) :
    cf (assemble w p) = cf (assemble w q) := by
  sorry

theorem network_descent {I E Z : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (p q : Config I E)
    (hp : stochasticNetwork p) (hq : stochasticNetwork q)
    (hs : project w p = project w q) : cf p = cf q := by
  sorry

theorem reduced_value {I E Z : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (p : Config I E)
    (hp : stochasticNetwork p) (s : Search I E)
    (hs : ∃ r, accepts w s r) (he : project w p = s) : cf p = reduced w cf s hs := by
  sorry

theorem network_values {I E Z Y : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (F : Z → Y) (z : Y) :
    (∃ p, stochasticNetwork p ∧ F (cf p) = z) ↔
      ∃ s, ∃ hs : ∃ r, accepts w s r, F (reduced w cf s hs) = z := by
  sorry

theorem ports_injective (o z : Coordinates) (h : ports o = ports z) : o = z := by
  sorry

theorem edge_scaling (p : Parameters) (v : Port → ℝ) :
    observe (multiply p v) = edgeScale (observe p) v := by
  sorry

theorem shared_factor {I E : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (i : I) (p q : I → Parameters)
    (h : ∀ j, j ≠ i → p j = q j) (t : Port) :
    ∃ z, (assemble w p).edge (owner i t) = leg (p i) t * z ∧
      (assemble w q).edge (owner i t) = leg (q i) t * z := by
  sorry

theorem other_edges {I E : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (i : I) (p q : I → Parameters)
    (h : ∀ j, j ≠ i → p j = q j) (e : E) (he : ∀ t, owner i t ≠ e) :
    (assemble w p).edge e = (assemble w q).edge e := by
  sorry

theorem factors_of_site {I E Z : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (cf : Config I E → Z) (hf : singleSite owner cf) :
    factors w cf := by
  sorry

theorem network_search {I E Z Y : Type} [Fintype I] (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (cf : Config I E → Z) (hf : singleSite owner cf)
    (F : Z → Y) (z : Y) :
    (∃ p, stochasticNetwork p ∧ F (cf p) = z) ↔
      ∃ s, ∃ hs : ∃ r, accepts w s r, F (reduced w cf s hs) = z := by
  sorry

theorem network_optimum {I E Z : Type} [Fintype I] (w : Wiring I E)
    (owner : I → Port → E) (hw : incidence w owner) (cf : Config I E → Z)
    (hf : singleSite owner cf) (F : Z → ℝ) (p : Config I E) (hp : stochasticNetwork p)
    (s : Search I E) (hs : ∃ r, accepts w s r) (he : project w p = s) :
    (∀ q, stochasticNetwork q → F (cf q) ≤ F (cf p)) ↔
      ∀ t, ∀ ht : ∃ r, accepts w t r, F (reduced w cf t ht) ≤ F (reduced w cf s hs) := by
  sorry

theorem message_exact {X : Type} (ok : X → Prop) (score : X → ℝ)
    (h : ∀ x, ok x → score x ≤ 5/4) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b < a * message ok score ↔ ∃ x, ok x ∧ b < a * score x := by
  sorry

theorem passes_local {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (r : ℝ) (h : passes w s p r) : localTest w s (root p) r := by
  sorry

theorem passes_link {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (e : E) (t : Port) (r : ℝ) :
    passes w s (.link p q e t) r ↔ passes w s p r ∧ 0 < s.weight e ∧
      ∃ z, passes w s q z ∧ s.weight e <
        signal s (root p) (w.first e).2 r * signal s (root q) t z := by
  sorry

theorem root_inside {I E : Type} (p : Plan I E) : inside p (root p) := by
  sorry

theorem endpoint_inside {I E : Type} (w : Wiring I E) (p : Plan I E)
    (h : treePlan w p) (f : E) (hf : used p f) :
    inside p (w.first f).1 ∧ ∀ z, w.second f = some z → inside p z.1 := by
  sorry

theorem fits_congr {I E : Type} (w : Wiring I E) (s : Search I E) (p : Plan I E)
    (h : treePlan w p) (x y : I → ℝ) (hx : fits w s p x)
    (he : ∀ i, inside p i → y i = x i) : fits w s p y := by
  sorry

theorem combine {I E : Type} (w : Wiring I E) (s : Search I E) (p q : Plan I E)
    (hp : treePlan w p) (hq : treePlan w q) (h : ∀ i, inside p i → ¬inside q i)
    (x y : I → ℝ) (hx : fits w s p x) (hy : fits w s q y) :
    ∃ z, fits w s p z ∧ fits w s q z ∧ z (root p) = x (root p) ∧ z (root q) = y (root q) := by
  sorry

theorem fits_join {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (x : I → ℝ) :
    fits w s (.join p q) x ↔ fits w s p x ∧ fits w s q x := by
  sorry

theorem fits_link {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (e : E) (t : Port) (x : I → ℝ)
    (ha : (w.first e).1 = root p) (hb : w.second e = some (root q,t)) :
    fits w s (.link p q e t) x ↔ fits w s p x ∧ fits w s q x ∧ 0 < s.weight e ∧
      s.weight e < signal s (root p) (w.first e).2 (x (root p)) *
        signal s (root q) t (x (root q)) := by
  sorry

theorem forest_extension {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : treePlan w p) (r : ℝ) :
    passes w s p r ↔ ∃ x, fits w s p x ∧ x (root p) = r := by
  sorry

theorem forest_fits {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : covers w p) (x : I → ℝ) : fits w s p x ↔ accepts w s x := by
  sorry

theorem forest_search {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (h : covers w p) :
    (∃ x, stochasticNetwork x ∧ project w x = s) ↔ ∃ r, passes w s p r := by
  sorry

end TriangleCoordinatesChallenge
