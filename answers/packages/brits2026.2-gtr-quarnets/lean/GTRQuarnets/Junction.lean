module

public import GTRQuarnets.Identification
public import GTRQuarnets.Routes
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

theorem spin_moment (phi : Mode d → X → ℝ) (P : Law3 X) :
    moments3 phi (spinLaw P) = rotate (moments3 phi P) := by
  funext i j k
  unfold moments3 spinLaw rotate
  conv_lhs => enter [2,a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem flip_moment (phi : Mode d → X → ℝ) (P : Law3 X) :
    moments3 phi (flipLaw P) = reverseLeaves (moments3 phi P) := by
  funext i j k
  unfold moments3 flipLaw reverseLeaves
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

namespace Loop

def profile (p : Loop) (r : Channels d) : Triangle d :=
  Triangle.ofChannels (p.backbone.arm r) (p.left.arm r) (p.right.arm r)
    (p.backbone.strict r) p.weight p.lo p.hi

theorem bounded (p : Loop) (r : Channels d) : (p.profile r).bounded :=
  Triangle.weights_bounded (p.backbone.strict r) (p.left.strict r) (p.right.strict r) p.lo p.hi

theorem spectrum {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (p : Loop) (a b c : Arm d) :
    moments3 phi (p.law pi K (kernel pi phi a.val) (kernel pi phi b.val) (kernel pi phi c.val)) =
      (p.profile r).observed (productMoment pi phi) a b c := by
  rw [law, Route.spectrum _ ke, Route.spectrum p.left ke, Route.spectrum p.right ke,
    product_spectrum h, product_spectrum h, product_spectrum h, product_spectrum h]
  exact triangle_spectrum h a b c _ _ _ (p.backbone.strict r) p.lo p.hi

end Loop

namespace Junction

def port (r : Channels d) : Junction → Port d
  | fork => Port.fork
  | child p => Port.hybrid (p.profile r) (p.bounded r)
  | parent p late => Port.parent (p.profile r) late

theorem incoming_port (r : Channels d) (j : Junction) :
    (j.port r).incoming = j.incoming := by
  cases j <;> rfl

def tail (r : Channels d) (u : Route) : Junction → Arm d
  | fork => u.arm r
  | child p => (u.arm r).comp (p.profile r).left
  | parent p true => (u.arm r).comp (p.profile r).right
  | parent p false => (u.arm r).comp (p.profile r).hybrid

def other (r : Channels d) (v : Route) : Junction → Arm d
  | fork => v.arm r
  | child p => (v.arm r).comp (p.profile r).right
  | parent p true => (v.arm r).comp (p.profile r).hybrid
  | parent p false => (v.arm r).comp (p.profile r).right

theorem spectrum {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (u v : Route) (t : Option Route) (j : Junction) :
    moments3 phi (j.law pi K u v t) =
      scaleThree (j.tail r u) (j.other r v) ((terminalArm t r).comp (j.port r).arm)
        ((j.port r).tensor (productMoment pi phi)) := by
  cases j with
  | fork =>
    rw [law, u.spectrum ke, v.spectrum ke, terminal_spectrum t ke, star_spectrum h]
    funext i j k
    simp [tail, other, port, Port.tensor, Port.arm, Arm.comp, scaleThree]
  | child p =>
    rw [law, u.spectrum ke, v.spectrum ke, terminal_spectrum t ke, Loop.spectrum h ke,
      Triangle.scale_observed]
    rfl
  | parent p late =>
    cases late
    · rw [law, flip_moment, spin_moment, u.spectrum ke, v.spectrum ke, terminal_spectrum t ke,
        Loop.spectrum h ke, Triangle.scale_observed]
      funext i j k
      simp only [reverseLeaves, rotate, scaleThree, port, Port.tensor, Port.arm, tail, other,
        Triangle.side, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [law, spin_moment, u.spectrum ke, v.spectrum ke, terminal_spectrum t ke,
        Loop.spectrum h ke, Triangle.scale_observed]
      funext i j k
      simp only [rotate, scaleThree, port, Port.tensor, Port.arm, tail, other,
        Triangle.side, ↓reduceIte]
      ring

theorem as_port {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (u v : Route) (j : Junction) :
    moments3 phi (j.law pi K u v none) =
      scaleThree (j.tail r u) (j.other r v) (j.port r).arm
        ((j.port r).tensor (productMoment pi phi)) := by
  rw [spectrum h ke]
  funext i k l
  simp only [scaleThree, terminalArm, Arm.comp, r.empty, one_mul]

theorem local_model {K : Family X} {r : Channels d}
    (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (u v z : Route) (j : Junction) :
    TripleModel (productMoment pi phi) (moments3 phi (j.law pi K u v (some z))) j.active := by
  rw [spectrum h ke]
  refine ⟨_, _, _, _, rfl, ?_⟩
  cases j with
  | fork => exact .inl ⟨id, rfl⟩
  | child p => exact .inr ⟨trivial, p.profile r, .inl rfl⟩
  | parent p late =>
    cases late
    · refine .inr ⟨trivial,(p.profile r).exchange,.inr (.inr ?_)⟩
      rw [← Triangle.exchange_norm]
      rfl
    · exact .inr ⟨trivial, p.profile r, .inr (.inl rfl)⟩

end Junction

end GTRQuarnets
