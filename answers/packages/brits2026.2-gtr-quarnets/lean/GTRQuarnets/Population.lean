module

public import GTRQuarnets.Split
public import GTRQuarnets.Cycle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

namespace Population

variable (S : Population X Y Ω) (phi : Mode d → X → ℝ)

omit [Fintype X] in
theorem pair_sym (i : Mode d) (a b : Y) : S.pair phi i a b = S.pair phi i b a := by
  apply Finset.sum_congr rfl
  intro s _
  ring

omit [Fintype X] in
theorem four_cross (a b c e : Y) :
    S.four phi a c b e = crossing (S.four phi a b c e) := by
  funext i j k l
  apply Finset.sum_congr rfl
  intro s _
  ring

omit [Fintype X] in
theorem four_cross' (a b c e : Y) :
    S.four phi a e b c = crossing (flipRight (S.four phi a b c e)) := by
  funext i j k l
  apply Finset.sum_congr rfl
  intro s _
  ring

variable {phi}

theorem first (h : stationaryBasis pi phi) (a b c e : Y) :
    S.tri phi a b c = fun i j k => S.four phi a b c e i j k 0 := by
  funext i j k
  simp [tri, four, h.2.2.1]

theorem second (h : stationaryBasis pi phi) (a b c e : Y) :
    S.tri phi a b e = fun i j k => S.four phi a b c e i j 0 k := by
  funext i j k
  simp [tri, four, h.2.2.1]

theorem third (h : stationaryBasis pi phi) (a b c e : Y) :
    S.tri phi c e a = fun i j k => S.four phi a b c e k 0 i j := by
  funext i j k
  simp only [tri, four, h.2.2.1, mul_one]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem fourth (h : stationaryBasis pi phi) (a b c e : Y) :
    S.tri phi c e b = fun i j k => S.four phi a b c e 0 k i j := by
  funext i j k
  simp only [tri, four, h.2.2.1, mul_one]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- A displayed cut with an independently switched trinet at each end. -/
def splitModel (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b c e : Y) : Prop :=
  ∃ (P Q : Port d) (t u v w z : Arm d), P.compatible Q ∧ t.strict ∧
    S.four phi a b c e = Arm.scale u v w z
      (contract (P.tensor (productMoment pi phi)) (Q.tensor (productMoment pi phi)) (P.span Q t).val)

theorem from_port_laws (a b c e : Y) (P Q : Port d) (root : P.compatible Q)
    (t u v w z : Arm d) (ht : t.strict) (L R : Law3 X)
    (left : moments3 phi (portLaw pi L) =
      scaleThree u v P.arm (P.tensor (productMoment pi phi)))
    (right : moments3 phi (portLaw pi R) =
      scaleThree w z Q.arm (Q.tensor (productMoment pi phi)))
    (generated : S.four phi a b c e = moments4 phi (bridgeLaw pi (kernel pi phi t.val) L R)) :
    S.splitModel pi phi a b c e := by
  refine ⟨P, Q, t, u, v, w, z, root, ht, ?_⟩
  rw [generated, bridge_contraction, left, right, contract_scale]
  rfl

theorem local_split (hd : 2 ≤ d) (h : stationaryBasis pi phi) {a b c e : Y}
    (hm : S.splitModel pi phi a b c e) :
    S.allows pi phi a b c e ∧ ¬ EdgeTest (S.four phi a c b e) ∧ ¬ EdgeTest (S.four phi a e b c) := by
  obtain ⟨P, Q, t, u, v, w, z, root, ht, eq⟩ := hm
  let L := P.tensor (productMoment pi phi)
  let R := Q.tensor (productMoment pi phi)
  let m := P.span Q t
  have hL : UnitPairs L := P.unit h
  have hR : UnitPairs R := Q.unit h
  have unique : UniqueEdge (S.four phi a b c e) := by
    rw [eq, Arm.scale_unique]
    exact Port.split_unique hd h P Q root ht
  rw [S.four_cross phi a b c e, S.four_cross' phi a b c e]
  refine ⟨⟨unique.1, ?_, ?_⟩, unique.2⟩
  · have x : S.tri phi a b c = scaleThree u v (w.comp m) L := by
      rw [S.first h a b c e, eq]
      funext i j k
      change u.val i * v.val j * w.val k * z.val 0 * contract L R m.val i j k 0 = _
      rw [contract_left hR, z.unit, scaleThree]
      simp only [Arm.comp]
      ring
    have y : S.tri phi a b e = scaleThree u v (z.comp m) L := by
      rw [S.second h a b c e, eq]
      funext i j k
      change u.val i * v.val j * w.val 0 * z.val k * contract L R m.val i j 0 k = _
      have cl : contract L R m.val i j 0 k = L i j k * m.val k := by
        simp [contract, hR.2.2, mul_ite]
      rw [cl, w.unit, scaleThree]
      simp only [Arm.comp]
      ring
    rw [detects, detects, x, y, star_iff _ _ _ _ hL, star_iff _ _ _ _ hL]
  · have x : S.tri phi c e a = scaleThree w z (u.comp m) R := by
      rw [S.third h a b c e, eq]
      funext i j k
      change u.val k * v.val 0 * w.val i * z.val j * contract L R m.val k 0 i j = _
      rw [contract_right hL, v.unit, scaleThree]
      simp only [Arm.comp]
      ring
    have y : S.tri phi c e b = scaleThree w z (v.comp m) R := by
      rw [S.fourth h a b c e, eq]
      funext i j k
      change u.val 0 * v.val k * w.val i * z.val j * contract L R m.val 0 k i j = _
      have cr : contract L R m.val 0 k i j = m.val k * R i j k := by
        simp [contract, hL.2.2, ite_mul]
      rw [cr, u.unit, scaleThree]
      simp only [Arm.comp]
      ring
    rw [detects, detects, x, y, star_iff _ _ _ _ hR, star_iff _ _ _ _ hR]

end Population

end GTRQuarnets
