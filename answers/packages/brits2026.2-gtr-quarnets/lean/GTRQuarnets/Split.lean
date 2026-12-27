module

public import GTRQuarnets.Orient
public import GTRQuarnets.PathLaw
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

/-- Local vertex type at an end of a quartet cut. -/
inductive Port (d : ℕ) where
  | fork
  | hybrid (p : Triangle d) (h : p.bounded)
  | parent (p : Triangle d) (late : Bool)

namespace Port

def tensor (C : Trinet d) : Port d → Trinet d
  | fork => C
  | hybrid p _ => p.norm C
  | parent p late => p.side C late

def arm : Port d → Arm d
  | fork => ⟨fun _ => 1, rfl, fun _ => one_pos⟩
  | hybrid p _ => p.hybrid
  | parent p _ => p.left

def incoming : Port d → Bool
  | hybrid _ _ => true
  | _ => false

def compatible (P Q : Port d) : Prop := P.incoming = false ∨ Q.incoming = false

def rev : Port d → Port d
  | fork => fork
  | hybrid p h => hybrid p.exchange (Triangle.exchange_bounded h)
  | parent p late => parent p (!late)

theorem rev_incoming (Q : Port d) : Q.rev.incoming = Q.incoming := by
  cases Q <;> rfl

theorem rev_arm (Q : Port d) (i : Mode d) : Q.rev.arm.val i = Q.arm.val i := by
  cases Q with
  | fork => rfl
  | hybrid p _ => exact p.exchange_hybrid i
  | parent _ _ => rfl

theorem rev_tensor (pi : X → ℝ) (phi : Mode d → X → ℝ) (Q : Port d) :
    reverseLeaves (Q.tensor (productMoment pi phi)) = Q.rev.tensor (productMoment pi phi) := by
  cases Q with
  | fork =>
    funext i j k
    exact productMoment_swap pi phi j i k
  | hybrid p _ => exact p.exchange_norm pi phi
  | parent p late => exact p.side_reverse _ late

theorem unit (P : Port d) (h : stationaryBasis pi phi) :
    UnitPairs (P.tensor (productMoment pi phi)) := by
  cases P with
  | fork => exact stationary_pairs h
  | hybrid p _ => exact normalized_pairs h p
  | parent p late => exact p.side_pairs h late

theorem parent_small (P : Port d) (hp : P.incoming = false) (i : Mode d) :
    P.arm.val i ≤ 1 := by
  cases P with
  | fork => exact le_rfl
  | hybrid p _ => contradiction
  | parent p _ =>
    by_cases hi : i = 0
    · rw [hi, Arm.unit]
    · exact ((p.U_lt i hi).trans (p.ratio_lt i hi)).le

theorem no_hybrid_tie (hd : 2 ≤ d) (P Q : Port d)
    (hp : P.incoming = false) (hq : Q.incoming = false)
    {b : Arm d} (hb : b.strict) :
    ¬ ∀ i, P.arm.val i * b.val i * Q.arm.val i = 1 := by
  intro tie
  obtain ⟨i, _, hi, _⟩ := distinct_modes hd
  have h₁ : P.arm.val i * b.val i < 1 :=
    (mul_lt_of_lt_one_right (P.arm.pos i) (hb i hi)).trans_le (P.parent_small hp i)
  have h₂ := (mul_le_of_le_one_right (mul_pos (P.arm.pos i) (b.pos i)).le
    (Q.parent_small hq i)).trans_lt h₁
  exact h₂.ne (tie i)

theorem hybrid_no_cross (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p : Triangle d) (pb : p.bounded) (Q : Port d) (hq : Q.incoming = false)
    {b : Arm d} (hb : b.strict) (tie : ∀ i, p.Z i * b.val i * Q.arm.val i = 1) :
    ¬ Across (join (p.norm (productMoment pi phi)) (Q.tensor (productMoment pi phi))) := by
  cases Q with
  | fork => exact Across.star_right hd h p
  | hybrid _ _ => contradiction
  | parent q late => exact no_crossing hd h p q pb late b.val (Arm.at_most_one hb) tie

theorem tied_unique (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (P Q : Port d) (root : P.compatible Q) {b : Arm d} (hb : b.strict)
    (tie : ∀ i, P.arm.val i * b.val i * Q.arm.val i = 1) :
    ¬ Across (join (P.tensor (productMoment pi phi)) (Q.tensor (productMoment pi phi))) := by
  have aux (V W : Port d) (hv : V.incoming = false)
      (e : ∀ i, V.arm.val i * b.val i * W.arm.val i = 1) :
      ¬ Across (join (V.tensor (productMoment pi phi)) (W.tensor (productMoment pi phi))) := by
    cases W with
    | hybrid p pb =>
      intro test
      have f (i : Mode d) : p.Z i * b.val i * V.arm.val i = 1 := by
        change ∀ j, V.arm.val j * b.val j * p.Z j = 1 at e
        rw [← e i]
        ring
      exact hybrid_no_cross hd h p pb V hv hb f (Across.switch (V.unit h) (normalized_pairs h p) test)
    | fork => exact (no_hybrid_tie hd V fork hv rfl hb e).elim
    | parent q late => exact (no_hybrid_tie hd V (parent q late) hv rfl hb e).elim
  rcases root with hp | hq
  · exact aux P Q hp tie
  · intro test
    have e (i : Mode d) : Q.arm.val i * b.val i * P.arm.val i = 1 := by
      rw [← tie i]
      ring
    exact aux Q P hq e (Across.switch (P.unit h) (Q.unit h) test)

def span (P Q : Port d) (b : Arm d) : Arm d := (P.arm.comp b).comp Q.arm

theorem wrong_edge (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (P Q : Port d) (root : P.compatible Q) {b : Arm d} (hb : b.strict) :
    ¬ EdgeTest (crossing (contract (P.tensor (productMoment pi phi))
      (Q.tensor (productMoment pi phi)) (P.span Q b).val)) := by
  intro test
  have cut := edge_crossing (P.unit h) (Q.unit h) (P.span Q b).unit test
  have tie := crossing_tie (P.unit h) (Q.unit h) (P.span Q b).unit (P.span Q b).pos cut
  rw [contract_unit _ _ tie] at cut
  exact tied_unique hd h P Q root hb tie cut

theorem split_unique (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (P Q : Port d) (root : P.compatible Q) {b : Arm d} (hb : b.strict) :
    UniqueEdge (contract (P.tensor (productMoment pi phi)) (Q.tensor (productMoment pi phi))
      (P.span Q b).val) := by
  refine ⟨edge_true (P.unit h) (Q.unit h) (P.span Q b).pos, wrong_edge hd h P Q root hb, ?_⟩
  rw [flip_contract, rev_tensor]
  have eq : (P.span Q b).val = (P.span Q.rev b).val := by
    funext i
    simp [span, Arm.comp, rev_arm]
  have rr : P.compatible Q.rev := by
    simpa only [compatible, rev_incoming] using root
  rw [eq]
  exact wrong_edge hd h P Q.rev rr hb

theorem observed_edge (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (P Q : Port d) (root : P.compatible Q) (b : Arm d) (hb : b.strict)
    (a c e f : Arm d) (L R : Law3 X)
    (left : moments3 phi (portLaw pi L) =
      scaleThree a c P.arm (P.tensor (productMoment pi phi)))
    (right : moments3 phi (portLaw pi R) =
      scaleThree e f Q.arm (Q.tensor (productMoment pi phi))) :
    UniqueEdge (moments4 phi (bridgeLaw pi (kernel pi phi b.val) L R)) := by
  rw [bridge_contraction, left, right, contract_scale, Arm.scale_unique]
  exact split_unique hd h P Q root hb

end Port

end GTRQuarnets
