module

public import WholeGeneML

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
open Finset
open scoped Classical

theorem merger_count {n : ℕ} (F : Forest n) :
    (mergers F).length = rate F ∧
    ∀ G ∈ mergers F, G.length+1 = F.length ∧ rate G < rate F := by
  exact Proof.merger_count F

theorem integral_depth {n : ℕ} (T : Topology n) (V : Forest n → ℝ)
    (k d : ℕ) (F : Forest n) (h : F.length ≤ k+1) (t : ℝ) :
    finiteEdge V (k+d) F t = finiteEdge V k F t ∧
    ancestral T (k+d) F = ancestral T k F := by
  exact Proof.integral_depth T V k d F h t

theorem draw_value {P : Type} (x : P → ℝ) (i : P) (d : ℕ) (c : Curve P) :
    (draw i d c).value x = atPoint x d c (x i) := by
  exact Proof.draw_value x i d c

theorem elevate {P : Type} (x : P → ℝ) (k d : ℕ) (c : Curve P) (z : ℝ) :
    atPoint x (d+k) (liftMany k d c) z = atPoint x d c z := by
  exact Proof.elevate x k d c z

theorem integrate (d : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    mix (d+1) b (1-Real.exp (-t)) (Real.exp (-t)) =
      Real.exp (-((↑(d+1):ℝ))*t) * b (d+1) +
      ∫ u in (0:ℝ)..t, Real.exp (-((↑(d+1):ℝ))*u) *
        ((d+1:ℝ) * mix d b (1-Real.exp (-(t-u))) (Real.exp (-(t-u)))) := by
  exact Proof.integrate d b t

theorem root_value {P : Type} {n : ℕ} (x : P → ℝ) (T : Topology n)
    (k : ℕ) (F : Forest n) : ancestral T k F = (root T k F).value x := by
  exact Proof.root_value x T k F

theorem edge_value {P : Type} {n : ℕ} (x : P → ℝ) (V : Forest n → ℝ)
    (B : Forest n → Circuit P) (e : ∀ G, V G = (B G).value x)
    (k : ℕ) (F : Forest n) (t : ℝ) :
    finiteEdge V k F t = atPoint x (rate F) (curve B k F) (Real.exp (-t)) := by
  exact Proof.edge_value x V B e k F t

theorem physical {P : Type} {v : ℕ} (d : Design v P) (x : P → ℝ)
    (h : valid d x) : encoded d (parameters d x) x ∧
    (∀ i p, 0 ≤ (parameters d x).duration i p) ∧
    (∀ i, (parameters d x).gamma i ∈ Set.Icc (0:ℝ) 1) := by
  exact Proof.physical d x h

theorem route_value {P : Type} {n : ℕ} (x : P → ℝ) (i : P)
    (V : Forest n → Forest n → ℝ) (B : Forest n → Forest n → Circuit P)
    (e : ∀ L M, V L M = (B L M).value x) (F L M : Forest n) :
    route (choose (x i)) V F L M = (route (.draw i) B F L M).value x := by
  exact Proof.route_value x i V B e F L M

theorem send_value {P : Type} {n v : ℕ} (d : Design v P) (w : Settings v)
    (x : P → ℝ) (h : encoded d w x) (i : Fin v) (p : Vertex v)
    (V : Continuation n v ℝ) (B : Continuation n v (Circuit P))
    (e : ∀ H, V H = (B H).value x) (F : Forest n) (H : State n v) :
    send w i p V F H = (sendCode d i p B F H).value x := by
  exact Proof.send_value d w x h i p V B e F H

theorem step_value {P : Type} {n v : ℕ} (N : Network v) (d : Design v P) (w : Settings v)
    (x : P → ℝ) (h : encoded d w x) (i : Fin v)
    (V : Continuation n v ℝ) (B : Continuation n v (Circuit P))
    (e : ∀ H, V H = (B H).value x) (H : State n v) :
    step N (fun j => choose (w.gamma j)) (send w) i V H =
    (step N (fun j => Circuit.draw (d.inheritance j)) (sendCode d) i B H).value x := by
  exact Proof.step_value N d w x h i V B e H

theorem topology_value {P : Type} {n v : ℕ} (N : Network v) (d : Design v P)
    (w : Settings v) (x : P → ℝ) (h : encoded d w x) (samples : Fin n → Vertex v)
    (T : Topology n) : likelihood N w samples T = (compile N d samples T).value x := by
  exact Proof.topology_value N d w x h samples T

theorem whole_value {P : Type} (c : Candidate P) (x : P → ℝ) (h : c.validAt x) :
    c.score x = c.program.value x := by
  exact Proof.whole_value c x h

theorem draw_depth {P : Type} (i : P) (c : Curve P) (d r : ℕ)
    (h : ∀ j, (c j).depth ≤ r) : (draw i d c).depth ≤ d+r := by
  exact Proof.draw_depth i c d r h

theorem topology_depth {P : Type} {n v : ℕ} (N : Network v) (d : Design v P)
    (s : Fin n → Vertex v) (T : Topology n) :
    (compile N d s T).depth ≤ v * (n.choose 2 + n) := by
  exact Proof.topology_depth N d s T

theorem joint_depth {P : Type} (c : Candidate P) :
    c.program.depth ≤ c.budget := by
  exact Proof.joint_depth c

theorem retention {P : Type} (C : Circuit P) (x y : P → ℝ) (h : cube x)
    (ρ : ℝ) (a : 0 ≤ ρ) (b : ρ ≤ 1) (e : tracks ρ x y) :
    ρ^C.depth * C.value x ≤ C.value y := by
  exact Proof.retention C x y h ρ a b e

theorem rounding {P : Type} (k : ℕ) (x : P → ℝ) (h : cube x) :
    ∃ j : P → Fin (k+1), interior (point k j) ∧ tracks (fraction k) x (point k j) := by
  exact Proof.rounding k x h

theorem global_grid {P I : Type} [Fintype P] [Fintype I] [Nonempty I]
    (C : I → Candidate P) (k : ℕ) :
    ∃ (i : I) (j : P → Fin (k+1)), interior (point k j) ∧ (C i).validAt (point k j) ∧
      (∀ a b, (C a).score (point k b) ≤ (C i).score (point k j)) ∧
      ∀ a x, cube x → (C a).validAt x →
        fraction k ^ (C a).budget * (C a).score x ≤ (C i).score (point k j) := by
  exact Proof.global_grid C k

theorem log_grid {P I : Type} [Fintype P] [Fintype I] [Nonempty I]
    (C : I → Candidate P) (k : ℕ) :
    ∃ (i : I) (j : P → Fin (k+1)), interior (point k j) ∧ (C i).validAt (point k j) ∧
      ∀ a x, cube x → (C a).validAt x → 0 < (C a).score x →
        0 < (C i).score (point k j) ∧ Real.log ((C a).score x) ≤
          Real.log ((C i).score (point k j)) + (C a).budget / (k+1:ℝ) := by
  exact Proof.log_grid C k

theorem box {P : Type} (C : Circuit P) (l u x : P → ℝ) (b : covered l u x) :
    C.value x ≤ envelope l u C := by
  exact Proof.box C l u x b

theorem exclusion {P : Type} (c r : Candidate P) (l u y : P → ℝ)
    (h : envelope l u c.program < r.score y) (x : P → ℝ) (b : covered l u x)
    (v : c.validAt x) : c.score x < r.score y := by
  exact Proof.exclusion c r l u y h x b v

theorem signal_counts {P : Type} [Fintype P] (C : Circuit P) (x f g : P → ℝ) :
    signal x f g C = ∑ i, (heads C x i * f i + tails C x i * g i) := by
  exact Proof.signal_counts C x f g

theorem gain_lower {P : Type} (C : Circuit P) (x y : P → ℝ)
    (h : interior x) (k : interior y) :
    C.value x + gain C x y ≤ C.value y := by
  exact Proof.gain_lower C x y h k

theorem ascent {P : Type} [Fintype P] (C : Circuit P) (x : P → ℝ) (w : ℝ)
    (h : interior x) (k : 0 < w) :
    interior (update C x w) ∧
    C.value x + ∑ i, penalty x (update C x w) w i ≤ C.value (update C x w) := by
  exact Proof.ascent C x w h k

theorem strict_step {P : Type} [Fintype P] (c : Candidate P)
    (x : P → ℝ) (w : ℝ) (h : interior x) (k : 0 < w) (e : update c.program x w ≠ x) :
    c.score x < c.score (update c.program x w) := by
  exact Proof.strict_step c x w h k e

theorem pullback {P R : Type} [Fintype R] [Fintype P] (t : Tape P R)
    (σ : R → Circuit P) (x f g : P → ℝ) (s : Sens P R) :
    pair σ x f g (backward x t (fun i => (σ i).value x) s) =
      pair (run t σ) x f g s := by
  exact Proof.pullback t σ x f g s

theorem all_counts {P R : Type} [Fintype R] [Fintype P] (t : Tape P R) (x : P → ℝ)
    (i : R) :
    forward x t (fun _ => 0) i = (result t i).value x ∧
    (sweep t x i).success = heads (result t i) x ∧
    (sweep t x i).failure = tails (result t i) x := by
  exact Proof.all_counts t x i

theorem history_value {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (h : History S P) (x : P → ℝ) (t : Slots S ℝ) :
    h.density x t = h.code.eval x t := by
  exact Proof.history_value h x t

theorem dated_value {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (d : Data S P) (x : P → ℝ) (t : Slots S ℝ) :
    dated d x t = total (joined d) x t := by
  exact Proof.dated_value d x t

theorem corner_weights {I : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t) :
    (∀ q, 0 ≤ mass c t q) ∧ (∑ q, mass c t q = 1) ∧
    ∀ i j, ∑ q, mass c t q * corner c q i j = t i j := by
  exact Proof.corner_weights c t p h

theorem dated_corner {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] (d : Data S P)
    (c : I → ℝ) (t : Slots S ℝ) (p : ∀ i, 0 < c i) (h : divides c t)
    (x : P → ℝ) (g : cube x) :
    ∃ q : ∀ i, S i, divides c (corner c q) ∧ dated d x t ≤ dated d x (corner c q) := by
  exact Proof.dated_corner d c t p h x g

theorem dated_fit {I P : Type} {S : I → Type} [Fintype P] [Fintype I]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (d : Data S P) (c : I → ℝ) (p : ∀ i, 0 < c i)
    (t : Slots S ℝ) (b : divides c t) (a : ∀ i j, 0 < t i j)
    (δ : ℝ) (h : δ ∈ Set.Ioc (0:ℝ) 1) (k : ℕ) :
    ∃ (q : ∀ i, S i) (j : P → Fin (k+1)),
      let u := perturbed (corner c q) t δ
      divides c u ∧ (∀ i r, 0 < u i r) ∧ interior (point k j) ∧
        ∀ x s, cube x → divides c s →
          Real.exp (-δ * limitTime (joined d) t) * fraction k ^ limitDepth (joined d) *
            dated d x s ≤ dated d (point k j) u := by
  exact Proof.dated_fit d c p t b a δ h k

theorem dated_cost {I P : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
    (d : Data S P) (t : Slots S ℝ) :
    limitDepth (joined d) ≤ estimate (fun b => b.routing.depth) d ∧
    limitTime (joined d) t ≤ estimate (fun b => exposure b.charge t) d := by
  exact Proof.dated_cost d t

theorem local_fit {I P : Type} {S : I → Type} [Fintype P] [Fintype I]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (d : Data S P) (c : I → ℝ) (p : ∀ i, 0 < c i)
    (t : Slots S ℝ) (b : divides c t) (a : ∀ i j, 0 < t i j)
    (δ : ℝ) (h : δ ∈ Set.Ioc (0:ℝ) 1) (k : ℕ) :
    ∃ (q : ∀ i, S i) (j : P → Fin (k+1)),
      let u := perturbed (corner c q) t δ
      divides c u ∧ (∀ i r, 0 < u i r) ∧ interior (point k j) ∧
        ∀ x s, cube x → divides c s →
          Real.exp (-δ * estimate (fun f => exposure f.charge t) d) *
            fraction k ^ estimate (fun f => f.routing.depth) d * dated d x s ≤
              dated d (point k j) u := by
  exact Proof.local_fit d c p t b a δ h k

end WholeGeneML
