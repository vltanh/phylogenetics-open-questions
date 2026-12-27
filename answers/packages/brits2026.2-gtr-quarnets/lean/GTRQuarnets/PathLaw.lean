module

public import GTRQuarnets.Probability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem independent_moments (phi : Mode d → X → ℝ) (P Q : X → X → ℝ)
    (i j k l : Mode d) :
    moments4 phi (independent4 P Q) i j k l =
      pairSignal phi P i j * pairSignal phi Q k l := by
  unfold moments4 independent4 pairSignal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem mixture_moments {S : Type} [Fintype S] (phi : Mode d → X → ℝ) (w : S → ℝ)
    (P : S → Law4 X) (i j k l : Mode d) :
    moments4 phi (mixture4 w P) i j k l = ∑ s, w s * moments4 phi (P s) i j k l := by
  simp only [moments4, mixture4, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2,a,2,b,2,c]; rw [Finset.sum_comm]
  conv_lhs => enter [2,a,2,b]; rw [Finset.sum_comm]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem port_moments (pi : X → ℝ) (phi : Mode d → X → ℝ) (L : Law3 X) (i j k : Mode d) :
    moments3 phi (portLaw pi L) i j k =
      coeff pi phi (fun x => pairSignal phi (L x) i j) k := by
  simp only [moments3, portLaw, coeff, pairSignal, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem spectral_bilinear (pi : X → ℝ) (phi : Mode d → X → ℝ) (t : Spectrum d)
    (F G : X → ℝ) :
    ∑ x, pi x * (∑ y, kernel pi phi t x y * (F x * G y)) =
      ∑ k, coeff pi phi F k * t k * coeff pi phi G k := by
  have eq (x : X) : ∑ y, kernel pi phi t x y * (F x * G y) =
      F x * act (kernel pi phi t) G x := by
    rw [act, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [eq, spectral_action, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => enter [1,1]; unfold coeff
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem bridge_contraction (pi : X → ℝ) (phi : Mode d → X → ℝ) (t : Spectrum d)
    (L R : Law3 X) :
    moments4 phi (bridgeLaw pi (kernel pi phi t) L R) =
      contract (moments3 phi (portLaw pi L)) (moments3 phi (portLaw pi R)) t := by
  funext i j k l
  simp only [bridgeLaw, mixture_moments, independent_moments, contract, port_moments]
  exact spectral_bilinear pi phi t (fun x => pairSignal phi (L x) i j)
    (fun y => pairSignal phi (R y) k l)

theorem contract_scale (a b c e x y : Arm d) (L R : Trinet d) (t : Spectrum d) :
    contract (scaleThree a b x L) (scaleThree c e y R) t =
      Arm.scale a b c e (contract L R (fun h => x.val h * t h * y.val h)) := by
  funext i j k l
  simp only [Arm.scale, scaleThree, contract, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

/-- A bridge port may itself be the hybrid on the left side. -/
theorem hybrid_parent_law (hd : 2 ≤ d) (h : stationaryBasis pi phi) (L R : Law3 X)
    (a b c e : Arm d) (p q : Triangle d) (pb : p.bounded) (late : Bool)
    (t : Arm d) (ht : t.strict)
    (hL : moments3 phi (portLaw pi L) =
      scaleThree a b p.hybrid (p.norm (productMoment pi phi)))
    (hR : moments3 phi (portLaw pi R) =
      scaleThree c e q.left (q.side (productMoment pi phi) late)) :
    UniqueEdge (moments4 phi (bridgeLaw pi (kernel pi phi t.val) L R)) := by
  rw [bridge_contraction, hL, hR, contract_scale, Arm.scale_unique]
  exact hybrid_parent_unique hd h p q pb late t.val t.unit
    (fun i => ⟨t.pos i, Arm.at_most_one ht i⟩)

theorem parent_parent_law (hd : 2 ≤ d) (h : stationaryBasis pi phi) (L R : Law3 X)
    (a b c e : Arm d) (p q : Triangle d) (u v : Bool) (t : Arm d) (ht : t.strict)
    (hL : moments3 phi (portLaw pi L) =
      scaleThree a b p.left (p.side (productMoment pi phi) u))
    (hR : moments3 phi (portLaw pi R) =
      scaleThree c e q.left (q.side (productMoment pi phi) v)) :
    UniqueEdge (moments4 phi (bridgeLaw pi (kernel pi phi t.val) L R)) := by
  rw [bridge_contraction, hL, hR, contract_scale, Arm.scale_unique]
  exact parent_parent_unique hd h p q u v t.val t.unit
    (fun i => ⟨t.pos i, Arm.at_most_one ht i⟩)

end GTRQuarnets
