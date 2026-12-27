module

public import GTRQuarnets.Model

@[expose] public section

open GTRQuarnets

namespace GTRQuarnetsChallenge

theorem kernel_comp {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (a b : Arm d) (x y : X) :
    ∑ z, kernel pi phi a.val x z * kernel pi phi b.val z y =
      kernel pi phi (a.comp b).val x y := by
  sorry

theorem kernel_mix {X : Type} {d : ℕ}
    (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b : Arm d)
    {w : ℝ} (lo : 0 < w) (hi : w < 1) (x y : X) :
    w * kernel pi phi a.val x y + (1 - w) * kernel pi phi b.val x y =
      kernel pi phi (a.mix b w lo hi).val x y := by
  sorry

theorem shared_basis {X Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (p : Paths Ω) (r : Rates d)
    {psi : Mode d → X → ℝ} (hpsi : stationaryBasis pi psi)
    (a : Spectrum d) (observed : kernel pi phi (p.pair r) = kernel pi psi a) :
    ∃ r' : Rates d, p.pair r' = a ∧
      ∀ t, kernel pi phi (r.edge t).val = kernel pi psi (r'.edge t).val := by
  sorry

theorem recover_arm {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Real.sqrt ((u * v) * (u * w) / (v * w)) = u := by
  sorry

theorem star_iff {d : ℕ}
    (C : Trinet d) (a b c : Arm d) {T : Trinet d} (hT : UnitPairs T) :
    StarTest C (scaleThree a b c T) ↔ T = C := by
  sorry

theorem product_norm {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (i j : Mode d) :
    ∑ k, productMoment pi phi i j k ^ 2 =
      ∑ k, productMoment pi phi i i k * productMoment pi phi j j k := by
  sorry

theorem nonconstant_structure_coefficient {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) :
    ∃ i j k : Fin (d + 1), i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
      productMoment pi phi i j k ≠ 0 := by
  sorry

theorem triangle_product_gap {x y z a b : ℝ} (hz : 0 < z)
    (hx' : x < 1) (hy' : y < 1) (hzx : z ≤ x) (hzy : z ≤ y)
    (ha : 0 < a) (hb : 0 < b) :
    (a * y + b * x) * (a * x + b * y) < x * y * ((a + b * z) * (a * z + b) / z) := by
  sorry

theorem active_trinet_fails_star {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) (f A B : Spectrum d)
    (hf0 : f 0 = 1)
    (hf : ∀ h : Fin (d + 1), h ≠ 0 → 0 < f h ∧ f h < 1)
    (hA : ∀ h : Fin (d + 1), 0 < A h) (hB : ∀ h : Fin (d + 1), 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    ∃ i j k : Fin (d + 1), trinetCoefficient pi phi f A B i j k ≠
      productMoment pi phi i j k * parentLeft f A B i *
        parentRight f A B j * hybridArm f A B k := by
  sorry

theorem trinet_test {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (a b c u v w : Arm d)
    (hu : u.strict) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    StarTest (productMoment pi phi) (moments3 phi (starLaw pi (kernel pi phi a.val)
      (kernel pi phi b.val) (kernel pi phi c.val))) ∧
    ¬ StarTest (productMoment pi phi) (moments3 phi (triangleLaw pi phi a b c u v w t)) := by
  sorry

theorem triple_test {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    {T : Trinet d} {active : Prop} (ht : TripleModel (productMoment pi phi) T active) :
    ¬ StarTest (productMoment pi phi) T ↔ active := by
  sorry

theorem four_cycle_middle_strict (b c A B : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let score := middleScores b c A B
    score.2.1 < score.1 ∧ score.2.1 < score.2.2 := by
  sorry

theorem cycle_middle {Y : Type} {q : Y → Y → ℝ} {u w v z : Y} (h : CyclePairs q u w v z) :
    Middle q u w v z := by
  sorry

theorem bridge_contraction {X : Type} [Fintype X] {d : ℕ}
    (pi : X → ℝ) (phi : Mode d → X → ℝ) (t : Spectrum d)
    (L R : Law3 X) :
    moments4 phi (bridgeLaw pi (kernel pi phi t) L R) =
      contract (moments3 phi (portLaw pi L)) (moments3 phi (portLaw pi R)) t := by
  sorry

theorem crossing_tie {d : ℕ} {L R : Trinet d} {b : Spectrum d}
    (hL : UnitPairs L) (hR : UnitPairs R) (h0 : b 0 = 1)
    (hb : ∀ i, 0 < b i) (test : Across (contract L R b)) (k : Mode d) : b k = 1 := by
  sorry

theorem double_triangle_exception_unique (r s k lambda : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hlambda : 0 < lambda) :
    ∀ ell ell' : ℝ, bridgeFactor r s k lambda ell = 1 →
      bridgeFactor r s k lambda ell' = 1 → ell = ell' := by
  sorry

theorem double_triangle_separation {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (pb : p.bounded) (late : Bool) (b : Spectrum d)
    (hb : ∀ k, b k ≤ 1) (tie : ∀ k, p.Z k * b k * q.U k = 1) :
    let T := join (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late)
    ¬ Across T ∧ ¬ Across (fun i j k l => T i j l k) := by
  sorry

theorem hybrid_parent_unique {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (pb : p.bounded) (late : Bool) (bridge : Spectrum d)
    (h0 : bridge 0 = 1) (hb : ∀ i, 0 < bridge i ∧ bridge i ≤ 1) :
    UniqueEdge (contract (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late)
      (fun k => p.Z k * bridge k * q.U k)) := by
  sorry

theorem parent_parent_unique {X : Type} [Fintype X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (s t : Bool) (bridge : Spectrum d)
    (h0 : bridge 0 = 1) (hb : ∀ i, 0 < bridge i ∧ bridge i ≤ 1) :
    UniqueEdge (contract (p.side (productMoment pi phi) s) (q.side (productMoment pi phi) t)
      (fun k => p.U k * bridge k * q.U k)) := by
  sorry

theorem pruned_split {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    {a b c e : Y} (g : S.prunedFour pi K a b c e) :
    S.allows pi phi a b c e ∧ ¬ EdgeTest (S.four phi a c b e) ∧ ¬ EdgeTest (S.four phi a e b c) := by
  sorry

theorem pruned_sectors {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    {S : Population X Y Ω} {K : Family X} {r : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    {v : View Y} (g : v.generates pi K S) {a b c : Y} (centre : v.three a b c) (x y : Y) :
    v.same x y ↔ S.together pi phi a b c x y := by
  sorry

theorem pruned_median {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    {S : Population X Y Ω} {K L : Family X} {r s : Channels d}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (ke : ∀ t, K t = kernel pi phi (r.edge t).val)
    (le : ∀ t, L t = kernel pi phi (s.edge t).val)
    {v w : View Y} (g : v.generates pi K S) (f : w.generates pi L S)
    {a b c : Y} (t : v.three a b c) (u : w.three a b c) : v.Matches w := by
  sorry

theorem gtr_identification {X Y Ω I J : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (S : Population X Y Ω) (g : G.GTR S d) (f : H.GTR S d) :
    G.Isomorphic H := by
  sorry

theorem rotation_tests {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    {S : Population X Y Ω} {psi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    (g : S.diagonal pi phi) (f : S.diagonal pi psi) (a b c e : Y) :
    (S.detects pi phi a b c ↔ S.detects pi psi a b c) ∧
    (EdgeTest (S.four phi a b c e) ↔ EdgeTest (S.four psi a b c e)) ∧
    (S.allows pi phi a b c e ↔ S.allows pi psi a b c e) := by
  sorry

theorem shared_mode {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ}
    {S : Population X Y Ω} {psi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    (g : S.diagonal pi phi) (f : S.diagonal pi psi) (j : Mode d) (hj : j ≠ 0) :
    ∃ i, i ≠ 0 ∧ S.pair phi i = S.pair psi j := by
  sorry

theorem commuting_identification {X Y Ω I J : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (S : Population X Y Ω) (g : G.commuting S d) (f : H.commuting S d) :
    G.Isomorphic H := by
  sorry

theorem gtr_commuting {X Y Ω I : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    (G : Skeleton Y I)
    (S : Population X Y Ω) (g : G.GTR S d) : G.commuting S d := by
  sorry

theorem tree_separation {X Y Ω I J : Type} [Fintype X] [Fintype Ω] {d : ℕ}
    [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (tree : ∀ j, ¬ (H.view j).cycle) (cycle : ∃ i, (G.view i).cycle)
    (S : Population X Y Ω) (g : G.GTR S d) : ¬ H.GTR S d := by
  sorry

theorem f81_collision {X : Type} [Fintype X] {pi : X → ℝ} (mass : ∑ x, pi x = 1)
    (f g h : X → ℝ) :
    F81.theta pi f g h (1 / 7) (7 / 10) = F81.triangle pi f g h (1 / 4) (4 / 25) := by
  sorry

theorem f81_patterns {X : Type} [Fintype X] [DecidableEq X]
    {pi : X → ℝ} (mass : ∑ x, pi x = 1) (s t u : ℝ) (a b c : X) :
    F81.theta pi (fun x => F81.kernel pi s x a) (fun x => F81.kernel pi t x b)
      (fun x => F81.kernel pi u x c) (1 / 7) (7 / 10) =
    F81.triangle pi (fun x => F81.kernel pi s x a) (fun x => F81.kernel pi t x b)
      (fun x => F81.kernel pi u x c) (1 / 4) (4 / 25) := by
  sorry

theorem gtr_overlap {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    {pi : X → ℝ} {phi : Mode d → X → ℝ} (h : stationaryBasis pi phi) :
    Generator pi (F81.family pi) d ∧
    (∃ u t b v : ℝ, 0 < u ∧ 0 < t ∧ 0 < b ∧ 0 < v ∧
      ∀ f g j : X → ℝ,
        F81.theta pi f g j (Real.exp (-u)) (Real.exp (-t)) =
          F81.triangle pi f g j (Real.exp (-b)) (Real.exp (-v))) := by
  sorry

end GTRQuarnetsChallenge
